import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

open Finset BigOperators

/-!
ProtoGalaxy vanishing-quotient error folding (Eagen–Gabizon, ePrint 2023/1106).

A relaxed instance carries an error polynomial
`P(X) = ∑_{i < m} eᵢ Lᵢ(X) + Z(X) K(X)`, where `Z` vanishes on the instance nodes
`ωⱼ` and `Lᵢ` is the Lagrange basis. Evaluating at `ωⱼ` therefore returns `eⱼ`.
Fresh unrelaxed rows have error `0`, so a fold of one accumulator and `k` fresh
rows keeps only the accumulator term `e_acc · L₀` on the verifier side.
For two nodes `{0, 1}` the quotient of `W(X)^d` against the linear combination of
powers is an explicit polynomial: constant `(w₁ - w₀)²` in degree 2, and the
linear factor `(w₁ - w₀) X + 2 w₀ + w₁` in degree 3.
-/

namespace VerifiedProtoGalaxy.VanishingQuotientError

variable {R : Type*} [CommRing R]

/-- Folded error `∑ eᵢ Lᵢ(X) + Z(X) · K(X)`. -/
def foldedError {m : ℕ} (e : Fin m → R) (L : Fin m → R → R) (Z K : R → R) (X : R) : R :=
  (∑ i : Fin m, e i * L i X) + Z X * K X

/-- `Z(ωⱼ) = 0` and a Kronecker basis `L` recover every instance error `eⱼ`. -/
theorem vanishing_quotient_recovers_instance_errors {m : ℕ}
    (P_eval : R → R) (e : Fin m → R) (L : Fin m → R → R) (Z K : R → R) (ω : Fin m → R)
    (hZ : ∀ j : Fin m, Z (ω j) = 0)
    (hL : ∀ i j : Fin m, L i (ω j) = if i = j then (1 : R) else 0)
    (hP : ∀ X : R, P_eval X = (∑ i : Fin m, e i * L i X) + Z X * K X)
    (j : Fin m) : P_eval (ω j) = e j := by
  rw [hP (ω j), hZ j, zero_mul, add_zero]
  rw [Finset.sum_eq_single j]
  · rw [hL j j, if_pos rfl, mul_one]
  · intro b _ hb
    rw [hL b j, if_neg hb, mul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- Fresh rows (`j ≠ 0`) contribute nothing, so the error sum is the slot-`0` term. -/
theorem fresh_instances_simplify_error_sum {k : ℕ}
    (e : Fin (k + 1) → R) (L : Fin (k + 1) → R → R) (X : R)
    (hFresh : ∀ j : Fin (k + 1), j ≠ 0 → e j = 0) :
    ∑ i : Fin (k + 1), e i * L i X = e 0 * L 0 X := by
  rw [Finset.sum_eq_single (0 : Fin (k + 1))]
  · intro j _ hj
    rw [hFresh j hj, zero_mul]
  · intro hj
    exact (hj (Finset.mem_univ 0)).elim

/-- Folding `k` fresh rows into one accumulator leaves `e_acc · L₀(X) + Z(X) · K(X)`. -/
theorem fresh_fold_verifier_side {k : ℕ}
    (e : Fin (k + 1) → R) (L : Fin (k + 1) → R → R) (Z K : R → R) (e_acc X : R)
    (hAcc : e 0 = e_acc) (hFresh : ∀ j : Fin (k + 1), j ≠ 0 → e j = 0) :
    foldedError e L Z K X = e_acc * L 0 X + Z X * K X := by
  unfold foldedError
  rw [fresh_instances_simplify_error_sum e L X hFresh, hAcc]

/-- Linear interpolation of two witness values on the nodes `0` and `1`. -/
def twoPointW (w0 w1 X : R) : R := (1 - X) * w0 + X * w1

/-- Lagrange weight of node `0` on `{0, 1}`. -/
def twoPointL0 (X : R) : R := 1 - X

/-- Lagrange weight of node `1` on `{0, 1}`. -/
def twoPointL1 (X : R) : R := X

/-- Vanishing polynomial of `{0, 1}`. -/
def twoPointZ (X : R) : R := X * (X - 1)

/-- Degree 2: `K(X) = (w₁ - w₀)²` is constant. -/
theorem quadratic_two_instance_explicit_quotient (w0 w1 X : R) :
    (twoPointW w0 w1 X) ^ 2
        - (twoPointL0 X * w0 ^ 2 + twoPointL1 X * w1 ^ 2)
      = twoPointZ X * (w1 - w0) ^ 2 := by
  unfold twoPointW twoPointL0 twoPointL1 twoPointZ
  ring

/-- Degree 3: `K₃(X) = (w₁ - w₀)² · ((w₁ - w₀) X + 2 w₀ + w₁)`. -/
theorem cubic_two_instance_explicit_quotient (w0 w1 X : R) :
    (twoPointW w0 w1 X) ^ 3
        - (twoPointL0 X * w0 ^ 3 + twoPointL1 X * w1 ^ 3)
      = twoPointZ X
          * ((w1 - w0) ^ 2 * ((w1 - w0) * X + 2 * w0 + w1)) := by
  unfold twoPointW twoPointL0 twoPointL1 twoPointZ
  ring

/-- The same cubic quotient, written as `(w₁ - w₀)² · (W(X) + w₀ + w₁)`. -/
theorem cubic_two_instance_quotient_via_sum (w0 w1 X : R) :
    (twoPointW w0 w1 X) ^ 3
        - (twoPointL0 X * w0 ^ 3 + twoPointL1 X * w1 ^ 3)
      = twoPointZ X
          * ((w1 - w0) ^ 2 * (twoPointW w0 w1 X + w0 + w1)) := by
  unfold twoPointW twoPointL0 twoPointL1 twoPointZ
  ring

end VerifiedProtoGalaxy.VanishingQuotientError
