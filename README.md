> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# oeis-a402915-lean

Standalone zero-import Lean `4.37.1` proof of the complete sufficient (`<-`) direction of [OEIS A402915](https://oeis.org/A402915) ([google-deepmind/formal-conjectures#12845](https://github.com/google-deepmind/formal-conjectures/pull/12845)): for **every** factorization `n = r * s` with `r >= 3` and `s >= 3`, there exist two non-congruent (modulo translation and 180-degree rotation) edge-connected `n`-ominoes with identical covariogram at every shift `u in Z x Z`.

## Construction

Given any natural numbers `r >= 3` and `s >= 3`, define:

- `A(r) = {(i, 0) | 0 <= i < r - 1} union {(0, 1)}` (`|A| = r`)
- `B(r, s) = {(0, 2*k) | 0 <= k < s - 1} union {(r - 1, 0)}` (`|B| = s`)
- `P = A(r) + B(r, s)` (Minkowski sum)
- `Q = A(r) - B(r, s)` (Minkowski difference)

Why all four properties hold without Fourier analysis:

1. **Exact size (`|P| = |Q| = r * s`):** Neither `A + B` nor `A - B` has any collisions (`addPt_inj`, `subPt_inj`, `nodup_P_and_Q`, `length_P_and_Q`).
2. **Polyomino (edge-connected):** Every cell in `P` and `Q` connects to `(0, 0)` by a path of edge-adjacent cells within `P` or `Q` (`memP_connected_to_zero`, `memQ_connected_to_zero`).
3. **Identical covariogram:** The 1-line swap bijection `(a1, b1, a2, b2) |-> (a1, b2, a2, b1)` maps `(a2 + b2) - (a1 + b1) = u` bijectively onto `(a2 - b1) - (a1 - b2) = u` (`cov_pair_bijection`, `covariogram_eq`).
4. **Non-congruent modulo translation and 180-degree rotation:** The topmost row cell count is strictly translation-invariant:
   - `P` has `max y = 2*(s - 2) + 1` with **1** cell;
   - `rotate180 P` has `max y = 0` with **at least 3** cells (`2*r - 2 >= 4`);
   - `Q` has `max y = 1` with **2** cells.
   Since `2 != 1` and `2 != >= 3`, `Q` is neither a translate of `P` nor a translate of `rotate180 P` (`top_row_distinguishes`, `not_translate_P_or_rot180`).

## Main theorem

`OEISA402915.oeis_a402915_sufficient`:

```lean
theorem oeis_a402915_sufficient (r s : Nat) (hr : 3 ≤ r) (hs : 3 ≤ s) :
    ∃ P Q : List Pt,
      P.Nodup ∧ Q.Nodup ∧
      P.length = r * s ∧ Q.length = r * s ∧
      IsPolyominoList P ∧ IsPolyominoList Q ∧
      (∀ u : Pt, covariogram P u = covariogram Q u) ∧
      (¬ ∃ v : Pt, ∀ q, q ∈ Q ↔ subPt q v ∈ P) ∧
      (¬ ∃ v : Pt, ∀ q, q ∈ Q ↔ negPt (subPt q v) ∈ P)
```

## Honest scope

- **Proved:** The full `<-` direction for ALL `r >= 3, s >= 3` (`n = r * s`), standalone in Lean `4.37.1` with zero imports, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, zero errors, zero warnings.
- **Open:** The converse `->` direction (uniqueness up to translation and 180-degree rotation when `n` cannot be factored as `r * s` with `r, s >= 3`).

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA402915.lean
shasum -a 256 -c SHA256SUMS.txt
```

- Lean `4.37.1` (`-DautoImplicit=false`): `0` errors, `0` warnings.
- `#print axioms` on `oeis_a402915_sufficient`, `covariogram_eq`, `nodup_P_and_Q`, `length_P_and_Q`, `not_translate_P_or_rot180`, `cov_pair_bijection`: all strictly `[propext, Classical.choice, Quot.sound]`.

## Author

Solo formalization by [@staccoverflow](https://x.com/staccoverflow).
