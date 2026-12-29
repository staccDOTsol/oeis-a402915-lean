# Changelog

## 2026-12-29T10:06:00Z

- Initial release of `oeis-a402915-lean`.
- Added `OEISA402915.lean` (`717` lines, `36,297` bytes, SHA256 `30b7602a72daff8fe27ccecbb81e340e351e6872f0a3355d669270f8758ce10c`): standalone zero-import Lean `4.37.1` proof of the complete sufficient (`<-`) direction of OEIS A402915 (`formal-conjectures#12845`) for all `r >= 3, s >= 3`.
- Added MIT `LICENSE`, `README.md`, `CHANGELOG.md`, and `SHA256SUMS.txt`.
- Verification: Lean `4.37.1` (`-DautoImplicit=false`) passes with `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `0` imports, and all exported theorems strictly within `[propext, Classical.choice, Quot.sound]`.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
