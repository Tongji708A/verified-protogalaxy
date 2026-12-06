import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

open Finset BigOperators

/-!
ProtoGalaxy β-power constraint aggregation and δ-perturbation
(Eagen–Gabizon, ePrint 2023/1106, Step 1).

Constraints `f 0, …, f (C - 1)` are packed as `∑ⱼ βʲ · fⱼ`.
Each challenge coordinate is perturbed affinely in the folding variable `x`,
and the two-bit equality weight expands as a degree-`2` polynomial in `x`.
-/

namespace VerifiedProtoGalaxy.ExponentialWeightingPoly

variable {R : Type*} [CommRing R]

/-- Power-weighted aggregate `∑ⱼ βʲ · fⱼ` of `C` constraints. -/
def powWeight {C : ℕ} (β : R) (f : Fin C → R) : R :=
  ∑ j : Fin C, β ^ (j : ℕ) * f j

/-- Affine update `βᵢ + x · δᵢ` of every challenge coordinate. -/
def betaUpdate {t : ℕ} (β δ : Fin t → R) (x : R) (i : Fin t) : R :=
  β i + x * δ i

/-- Two-coordinate equality weight after the same affine update. -/
def binaryEqWeight (β0 β1 δ0 δ1 x : R) : R :=
  (β0 + x * δ0) * (β1 + x * δ1)

/-- Scalar factors pass through a finite sum. -/
lemma mul_sum_fin {C : ℕ} (a : R) (g : Fin C → R) :
    a * ∑ j : Fin C, g j = ∑ j : Fin C, a * g j := by
  refine Finset.induction_on (univ : Finset (Fin C)) ?_ ?_
  · simp
  · intro x t hx ih
    rw [Finset.sum_insert hx, Finset.sum_insert hx, mul_add, ih]

/-- A zero constraint vector has power-weight zero, for every `β`. -/
theorem powWeight_zero_of_all_zero {C : ℕ} (β : R) (f : Fin C → R)
    (hf : ∀ j : Fin C, f j = 0) :
    ∑ j : Fin C, (β ^ (j : ℕ)) * f j = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [hf j, mul_zero]

/-- The aggregate is linear in the constraint vector and homogeneous in a scalar. -/
theorem powWeight_linear {C : ℕ} (β α : R) (f1 f2 : Fin C → R) :
    ∑ j : Fin C, (β ^ (j : ℕ)) * (f1 j + α * f2 j) =
      (∑ j : Fin C, (β ^ (j : ℕ)) * f1 j) +
        α * (∑ j : Fin C, (β ^ (j : ℕ)) * f2 j) := by
  have hsplit :
      ∑ j : Fin C, (β ^ (j : ℕ)) * (f1 j + α * f2 j) =
        ∑ j : Fin C, ((β ^ (j : ℕ)) * f1 j + α * ((β ^ (j : ℕ)) * f2 j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit, Finset.sum_add_distrib, ← mul_sum_fin]

/-- Adding constraint vectors adds their power-weights. -/
theorem powWeight_add {C : ℕ} (β : R) (f1 f2 : Fin C → R) :
    powWeight β (fun j => f1 j + f2 j) = powWeight β f1 + powWeight β f2 := by
  unfold powWeight
  simp_rw [mul_add]
  exact Finset.sum_add_distrib

/-- Scaling every constraint scales the aggregate. -/
theorem powWeight_smul {C : ℕ} (β α : R) (f : Fin C → R) :
    powWeight β (fun j => α * f j) = α * powWeight β f := by
  unfold powWeight
  have hcomm :
      ∑ j : Fin C, β ^ (j : ℕ) * (α * f j) =
        ∑ j : Fin C, α * (β ^ (j : ℕ) * f j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hcomm, ← mul_sum_fin]

/-- At folding parameter `0` the δ-perturbation is the identity on `β`. -/
theorem delta_perturbation_at_zero {t : ℕ} (β δ : Fin t → R) :
    betaUpdate β δ 0 = β := by
  funext i
  unfold betaUpdate
  rw [zero_mul, add_zero]

/-- The update is affine in the folding parameter. -/
theorem betaUpdate_add {t : ℕ} (β δ : Fin t → R) (x y : R) :
    betaUpdate β δ (x + y) = fun i => betaUpdate β δ x i + y * δ i := by
  funext i
  unfold betaUpdate
  ring

/-- Degree-`t` expansion of the two-bit equality weight in the folding variable. -/
theorem binary_eq_weight_update_degree1 (β0 β1 δ0 δ1 x : R) :
    (β0 + x * δ0) * (β1 + x * δ1) =
      (β0 * β1) + x * (β0 * δ1 + δ0 * β1) + x ^ 2 * (δ0 * δ1) := by
  ring

/-- The same expansion, read off `betaUpdate` on `Fin 2`. -/
theorem binary_eq_weight_fin (β δ : Fin 2 → R) (x : R) :
    betaUpdate β δ x 0 * betaUpdate β δ x 1 =
      β 0 * β 1 + x * (β 0 * δ 1 + δ 0 * β 1) + x ^ 2 * (δ 0 * δ 1) := by
  unfold betaUpdate
  exact binary_eq_weight_update_degree1 (β 0) (β 1) (δ 0) (δ 1) x

/-- Constant term of the two-bit weight is the unperturbed product. -/
theorem binaryEqWeight_at_zero (β0 β1 δ0 δ1 : R) :
    binaryEqWeight β0 β1 δ0 δ1 0 = β0 * β1 := by
  unfold binaryEqWeight
  rw [binary_eq_weight_update_degree1]
  ring

/-- One-bit equality factor `(1 - β + β · b)` after the perturbation. -/
theorem oneBit_eq_update (β δ b x : R) :
    (1 - (β + x * δ) + (β + x * δ) * b) =
      (1 - β + β * b) + x * (δ * b - δ) := by
  ring

end VerifiedProtoGalaxy.ExponentialWeightingPoly
