# Twelve rank-six covariance completions

John Tripodo

[Paper on Hexagon](https://hexagonmath.org/2612.06710v1) · [Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000144&version=1) · [Registered source](https://github.com/jjtripodo-lgtm/atlas-twelve-covariance-lean/tree/9fd017d12158b8cde7e32b0ce9bf34a89ced7c03)

Palomar registered 5 Lean declarations at commit `9fd017d12158`. See [comparator.json](https://github.com/jjtripodo-lgtm/atlas-twelve-covariance-lean/blob/9fd017d12158b8cde7e32b0ce9bf34a89ced7c03/comparator.json) for the exact theorem names.

Consider a symmetric order-ten matrix with 45 off-diagonal entries fixed. Its unknown diagonal is constrained by rank at most six. These results establish an exact twelve-point rational fixture, the generic complex count, and a nonempty open real region of positive-definite observed covariance matrices with twelve admissible rank-six PSD Gram components, all strict positive diagonal uniqueness residuals. Under one fixed full-support triangular anchor pattern there are precisely 768 signed loading matrices (64 column signs per Gram component).

## Comparator endpoints (exact scope)

- `AtlasK4SeedCalibration.count12`: the complex affine diagonal fibre at the literal fixture has cardinality 12.
- `AtlasK4SeedCalibration.physical_regular`: each member of that fibre has rank six, an invertible six-pivot and an invertible normal-coordinate matrix.
- `AtlasK4SeedCalibration.generic_complex_twelve_rank_six`: a nonzero polynomial specifies a nonempty Zariski-open set in the complex off-diagonal observation space with exactly twelve distinct completions, each of rank six.
- `AtlasCovarianceLoadings.covariance_twelve_loading_classes`: a nonempty open real positive-definite covariance region has exactly twelve admissible six-factor Gram-diagonal loading classes, with positive uniqueness residuals. All corresponding loadings have rank six, and equal-Gram loadings differ by a right orthogonal transformation, including reflections.
- `AtlasAnchoredCovarianceFullSupport.covariance_exact_768_full_support`: on a nonempty open real covariance region there are exactly 768 admissible anchored loading matrices with every permitted entry nonzero. This finite count is for the fixed triangular anchor pattern, not all unconstrained loading matrices.

A loading class is its Gram-component diagonal, canonically equivalent to the loading and diagonal residual modulo the full orthogonal group. The result concerns covariance identifiability, not independence of latent distributions or other dimensions.

## Supplementary kernel statements

- `AtlasK4FixedPencil.actual_complex_classification`: exact polarized seven-minor row-span dimension 1012, and projective exhaustion of the twelve finite seeds with no point at infinity.
- `AtlasK4SeedCalibration.local_complex_count_twelve`, `AtlasK4RealChamber.eventually_all_twelve_psd`, `AtlasK4RealChamber.open_covariance_exactly_twelve`: local complex count and all-real PSD chamber.
- `AtlasK4SeedCalibration.regular_rank_six_fiber_bound`: conditional all-data cap on regular rank-six completions; no general assertion about singular exceptional fibres or positive-dimensional components.

These supplementary statements are not additional Comparator endpoints. No assertion of scheme length or universal exceptional-fibre cardinality is made. Earlier classical work established regularity and continuation and reported numerical ambiguity at the critical (10,6) equality case. The proposed contribution is the exact exhaustive certificate and simultaneously admissible PSD attainment, not priority for numerical nonuniqueness.

## Build

Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From package root retrieve pinned dependencies and binary cache, then run `lake --wfail build`. The solution uses only standard axioms. Build receipts must report the exact frozen source. The protected official default-kernel Comparator passed on the repaired archive, on all five advertised endpoints. The challenge's theorem placeholders are intentional and are absent from the solution.
