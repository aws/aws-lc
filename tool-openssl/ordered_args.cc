// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

#include <algorithm>
#include <string>
#include <utility>
#include <vector>

#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "internal.h"

namespace ordered_args {

bool ParseOrderedKeyValueArguments(ordered_args_map_t &out_args,
                                   args_list_t &extra_args,
                                   const args_list_t &args,
                                   const argument_t *templates) {
  out_args.clear();
  extra_args.clear();

  std::vector<std::string> exclusive_boolean_args;

  for (size_t i = 0; i < args.size(); i++) {
    const std::string &arg = args[i];
    const argument_t *templ = nullptr;
    for (size_t j = 0; templates[j].name[0] != 0; j++) {
      if (strcmp(arg.c_str(), templates[j].name) == 0) {
        templ = &templates[j];
        break;
      }
    }

    if (templ == nullptr) {
      if (::IsFlag(arg)) {
        // Print only the name of a -name=value argument, since the value may
        // be a key or password.
        const size_t equals = arg.find('=');
        if (equals == std::string::npos) {
          fprintf(stderr, "Unknown flag: %s\n", arg.c_str());
        } else {
          fprintf(stderr,
                  "Unknown flag: %s (the -name=value form is not supported)\n",
                  arg.substr(0, equals).c_str());
        }
        return false;
      }
      extra_args.push_back(arg);
      continue;
    }


    if (templ->type == kBooleanArgument ||
        templ->type == kExclusiveBooleanArgument) {
      out_args.push_back(std::pair<std::string, std::string>(arg, ""));
      if (templ->type == kExclusiveBooleanArgument) {
        exclusive_boolean_args.push_back(arg);
      }
    } else {
      if (i + 1 >= args.size()) {
        fprintf(stderr, "Missing argument for option: %s\n", arg.c_str());
        return false;
      }

      out_args.push_back(std::pair<std::string, std::string>(arg, args[++i]));
    }
  }

  if (exclusive_boolean_args.size() > 1) {
    fprintf(stderr, "These arguments cannot be used together: ");
    for (size_t i = 0; i < exclusive_boolean_args.size(); ++i) {
      fprintf(stderr, "%s%s", exclusive_boolean_args[i].c_str(),
              (i < exclusive_boolean_args.size() - 1) ? ", " : "\n");
    }
    return false;
  }

  for (size_t j = 0; templates[j].name[0] != 0; j++) {
    const argument_t *templ = &templates[j];
    if (templ->type == kRequiredArgument &&
        !HasArgument(out_args, templ->name)) {
      fprintf(stderr, "Missing value for required argument: %s\n", templ->name);
      return false;
    }
  }

  return true;
}

bool GetUnsigned(unsigned *out, const std::string &arg_name,
                 unsigned default_value, const ordered_args_map_t &args) {
  auto it = FindArg(args, arg_name);
  if (it == args.end()) {
    *out = default_value;
    return true;
  }

  const std::string &value = it->second;
  if (value.empty()) {
    return false;
  }

  errno = 0;
  char *endptr = nullptr;
  unsigned long int num = strtoul(value.c_str(), &endptr, 10);
  if (num == ULONG_MAX && errno == ERANGE) {
    return false;
  }
  if (endptr == nullptr || endptr == value.c_str()) {
    return false;
  }
  if (*endptr != 0 || num > UINT_MAX) {
    return false;
  }
  *out = static_cast<unsigned>(num);

  return true;
}

bool GetString(std::string *out, const std::string &arg_name,
               std::string default_value, const ordered_args_map_t &args) {
  auto it = FindArg(args, arg_name);
  if (it == args.end()) {
    *out = default_value;
    return true;
  }

  const std::string &value = it->second;
  *out = value;

  return true;
}

bool GetBoolArgument(bool *out, const std::string &arg_name,
                     const ordered_args_map_t &args) {
  auto it = FindArg(args, arg_name);
  if (it == args.end()) {
    // Boolean argument not found
    *out = false;
  } else {
    *out = true;
  }

  return true;
}

bool GetExclusiveBoolArgument(std::string *out_arg, const argument_t *templates,
                              std::string default_out_arg,
                              const ordered_args_map_t &args) {
  *out_arg = std::move(default_out_arg);

  for (size_t i = 0; templates[i].name[0] != 0; i++) {
    const argument_t *templ = &templates[i];
    if (templ->type == kExclusiveBooleanArgument) {
      auto it = FindArg(args, templ->name);
      if (it != args.end()) {
        *out_arg = templ->name;
        break;
      }
    }
  }

  return true;
}

void GetLastString(std::string *out, const std::string &arg_name,
                   std::string default_value, const ordered_args_map_t &args) {
  for (auto it = args.rbegin(); it != args.rend(); ++it) {
    if (it->first == arg_name) {
      *out = it->second;
      return;
    }
  }
  *out = std::move(default_value);
}

std::string GetLastOption(std::initializer_list<const char *> options,
                          std::string default_option,
                          const ordered_args_map_t &args) {
  for (auto it = args.rbegin(); it != args.rend(); ++it) {
    if (std::find(options.begin(), options.end(), it->first) != options.end()) {
      return it->first;
    }
  }
  return default_option;
}

}  // namespace ordered_args
