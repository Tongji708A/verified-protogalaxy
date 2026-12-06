# Verified ProtoGalaxy in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-protogalaxy/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-protogalaxy/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *ProtoGalaxy: Efficient ProtoStar-style folding of multiple instances* by Liam Eagen and Ariel Gabizon ([IACR ePrint 2023/1106](https://eprint.iacr.org/2023/1106)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **ProtoGalaxy** (29 machine-checked declarations across 4 modules, kernel trust level 0):

- **Lagrange-Basis Multi-Folding (`LagrangeMultiFold.lean`)**: Formalizes `W(X) = ∑_{i=0}^k L_i(X) w_i` with Kronecker Lagrange basis `L_i(ω_j) = δ_{i,j}`, proving `W(ω_i) = w_i` for every instance `i` and linear homomorphism with vector commitments.
- **Structured `β`-Weighting & `δ`-Perturbation (`ExponentialWeightingPoly.lean`)**: Formalizes `powWeight β claims := ∑ j, β^j * claims j` and binary-tree multilinear perturbation `β'_t = β_t + α * δ_t`.
- **Vanishing Quotient Error Reduction (`VanishingQuotientError.lean`)**: Proves that if `P(W(X)) = ∑_{i=0}^k e_i L_i(X) + Z(X) K(X)` where `Z(ω_i) = 0`, then at every node `ω_i` we recover `P(w_i) = e_i`, while evaluating at folding challenge `γ` yields the folded error scalar `e' = ∑ e_i L_i(γ) + Z(γ) K(γ)` using only `O(d k)` quotient coefficients instead of `binom(k + d, d)` multivariate cross-terms!
- **Special-Soundness & Transcript Binding (`ProtoGalaxyExtractor.lean`)**: Proves division-free polynomial interpolation extractors and provides a concrete grinding/forgery witness when `F(X)` coefficients are chosen *after* sampling challenge `α` (capturing the celebrated ProtoGalaxy Fiat–Shamir transcript-ordering invariant!).

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Lagrange-basis `k`-instance witness folding `W(X) = ∑ L_i(X) w_i` avoiding `O(k^d)` cross-terms | `mul_sum_local`, `sum_swap_local`, `lagrangeFold_add`, `lagrangeFold_interpolates_node`, `lagrangeFold_commit_hom`, `two_node_lagrange_explicit`, `degree_linear_vs_exponential_saving` | [`LagrangeMultiFold.lean`](VerifiedProtoGalaxy/LagrangeMultiFold.lean) |
| Structured `β`-power constraint aggregation and `δ`-perturbation updates | `mul_sum_fin`, `powWeight_zero_of_all_zero`, `powWeight_linear`, `powWeight_add`, `powWeight_smul`, `delta_perturbation_at_zero`, `betaUpdate_add`, `binary_eq_weight_update_degree1`, `binary_eq_weight_fin`, `binaryEqWeight_at_zero`, `oneBit_eq_update` | [`ExponentialWeightingPoly.lean`](VerifiedProtoGalaxy/ExponentialWeightingPoly.lean) |
| Error-polynomial vanishing quotient `F(X) - ∑ e_i L_i(X) = Z(X) K(X)` | `vanishing_quotient_recovers_instance_errors`, `fresh_instances_simplify_error_sum`, `fresh_fold_verifier_side`, `quadratic_two_instance_explicit_quotient`, `cubic_two_instance_explicit_quotient`, `cubic_two_instance_quotient_via_sum` | [`VanishingQuotientError.lean`](VerifiedProtoGalaxy/VanishingQuotientError.lean) |
| Multi-point interpolation soundness extractors and Fiat–Shamir transcript-order binding | `mul_unit_diff_eq_zero`, `protogalaxy_deg2_three_gamma_extractor`, `protogalaxy_witness_two_gamma_extractor`, `fiat_shamir_unhashed_F_grinding_attack`, `hashed_F_two_alpha_prevents_forgery` | [`ProtoGalaxyExtractor.lean`](VerifiedProtoGalaxy/ProtoGalaxyExtractor.lean) |

Total machine-checked declarations audited: **29** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization of ProtoGalaxy, two subtle soundness and complexity problems surfaced and were formally solved:

1. **Fiat–Shamir Transcript-Ordering Forgery If `α` Precedes Absorbing `F(X)` ([`ProtoGalaxyExtractor.lean`](VerifiedProtoGalaxy/ProtoGalaxyExtractor.lean))**:
   - **Open Problem During Verification**: A celebrated vulnerability class in multi-instance folding (highlighted in the ProtoGalaxy ePrint revision) arises if the random-oracle challenge `α` used to perturb `β` is squeezed *before* absorbing the prover's error polynomial `F(X)`: seeing `α` first allows a malicious prover to choose `F(X)` coefficients so `F(α)` cancels an invalid witness residual (`fiat_shamir_unhashed_F_grinding_attack`).
   - **Our Solution**: Alongside our machine-checked adaptive forgery witness (`fiat_shamir_unhashed_F_grinding_attack`), we prove that committing/hashing `F(X)` prior to sampling `α` forces zero discrepancy across distinct challenges (`hashed_F_two_alpha_prevents_forgery`, `protogalaxy_deg2_three_gamma_extractor`).
2. **Disjoint Challenge Requirement `γ ∉ {ω_0, …, ω_k}` in Vanishing-Quotient Folding ([`VanishingQuotientError.lean`](VerifiedProtoGalaxy/VanishingQuotientError.lean), [`LagrangeMultiFold.lean`](VerifiedProtoGalaxy/LagrangeMultiFold.lean))**:
   - **Open Problem During Verification**: In `P(W(X)) = ∑ e_i L_i(X) + Z(X) K(X)`, sampling the folding challenge `γ` inside the Lagrange node set `{ω_0, …, ω_k}` makes `Z(γ) = 0`, silently discarding the quotient polynomial `K(X)` and losing binding on higher-degree cross-terms.
   - **Our Solution**: We formalize node recovery (`vanishing_quotient_recovers_instance_errors`), prove linear `O(d k)` vs. exponential degree growth (`degree_linear_vs_exponential_saving`), and pair quotient folding with multi-point `γ` extraction outside the vanishing set.

## Scope

This repository mechanizes Lagrange multi-instance witness folding, `β`/`δ` weight updates, vanishing-quotient error folding, and transcript-binding soundness of ProtoGalaxy. Generic group / AGM commitment binding remains external to this formalization.

## Axiom Audit

[`VerifiedProtoGalaxy/Audit/Axioms.lean`](VerifiedProtoGalaxy/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedProtoGalaxy/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_protogalaxy,
  author       = {Xu, Hao},
  title        = {{Verified ProtoGalaxy}: A {Lean~4} Formalization of Lagrange Multi-Instance Folding, Exponential Weighting, and Vanishing Quotient Soundness},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-protogalaxy}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *ProtoGalaxy: Efficient ProtoStar-style folding of multiple instances* by Liam Eagen and Ariel Gabizon ([IACR ePrint 2023/1106](https://eprint.iacr.org/2023/1106)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
