# Latest Semantic Version Tag Action

A GitHub Action that determines the latest tagged git release following semantic versioning and outputs that value for subsequent steps to use.

## Inputs

| Input | Description | Required | Default | Allowed Values |
|-------|-------------|----------|---------|----------------|
| `release` | The release type to filter tags by | Yes | `main` | `main`, `fips1`, `fips2`, `fips3`, `fips4` |
| `path` | The path containing the git repository to check | No | `.` | Any valid directory path |

## Outputs

| Output | Description |
|--------|-------------|
| `latest-tag` | The latest semantic version tag (format depends on release type) |
| `latest-version` | The latest semantic version without the prefix (format depends on release type) |

### Tag Formats by Release Type

- For `main` release: Tags in `vX.Y.Z` format (e.g., `v1.2.3`)
- For `fips1`, `fips2`, and `fips3`: Tags in `AWS-LC-FIPS-N.Y.Z` format (e.g., `AWS-LC-FIPS-1.2.3` for `fips1`)
- For `fips4`: Published, non-prerelease GitHub releases tagged exactly `v4.Y.Z`

## Usage

```yaml
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v3
      
      - name: Get Latest Tag
        id: latest-tag
        uses: ./.github/actions/latest-semver-tag
        with:
          release: 'main'  # Defaults to main
          path: '.'   # Optional: Directory containing the git repository
      
      - name: Use Latest Tag
        run: |
          echo "Latest tag is ${{ steps.latest-tag.outputs.latest-tag }}"
          echo "Latest version is ${{ steps.latest-tag.outputs.latest-version }}"
```

## How It Works

This action:

1. Validates the `release` input and the repository at `path`.
2. For `fips4`, queries all pages of GitHub releases for that repository and filters by the format above. For the other selectors, fetches git tags and matches the corresponding tag format.
3. Sorts matching tags by version and outputs the highest tag and its version without the prefix. Fails if there is no matching tag.

## Requirements

- `fips4` requires `gh` and an authenticated GitHub CLI environment. In Actions, set `GH_TOKEN: ${{ github.token }}` on the step that uses this action (`contents: read` is sufficient).
- The other selectors require a checkout that can fetch tags from its git remote.

## Tests

Run `bash .github/actions/latest-semver-tag/test-get-latest-tag.sh` from the repository root. The test uses `jq` and a mocked `gh`; it does not contact GitHub.
