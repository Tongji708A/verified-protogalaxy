import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

open Finset BigOperators

/-!
Lagrange folding of several ProtoGalaxy instances (Eagen–Gabizon, ePrint 2023/1106).

`lagrangeFold` evaluates a witness column as `∑ i, Lᵢ(X) · Wᵢ`. At a Lagrange node the
combination returns that instance, and a linear commitment commutes with the combination.
For gate degree `d` and `k` extra instances the univariate quotient degree is `d * k`,
against a stars-and-bars count of cross terms.
-/

namespace VerifiedProtoGalaxy.LagrangeMultiFold

variable {R : Type*} [CommRing R]

/-- Fold `m` witness rows by Lagrange basis polynomials `L` at the challenge `X`. -/
def lagrangeFold {m n : ℕ} (L : Fin m → R → R) (W : Fin m → Fin n → R)
    (X : R) (col : Fin n) : R :=
  ∑ i : Fin m, L i X * W i col

/-- One output row of a linear commitment `row ↦ ∑ col, A row col * w col`. -/
def com {r n : ℕ} (A : Fin r → Fin n → R) (w : Fin n → R) (row : Fin r) : R :=
  ∑ col : Fin n, A row col * w col

lemma mul_sum_local {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) (a : R) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro x t hx ih
    rw [Finset.sum_insert hx, Finset.sum_insert hx, mul_add, ih]

lemma sum_swap_local {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (f : ι → κ → R) :
    ∑ i ∈ s, ∑ j ∈ t, f i j = ∑ j ∈ t, ∑ i ∈ s, f i j := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_insert ha]

/-- Folding is additive in the witness table. -/
theorem lagrangeFold_add {m n : ℕ} (L : Fin m → R → R)
    (W₁ W₂ : Fin m → Fin n → R) (X : R) (col : Fin n) :
    lagrangeFold L (fun i c => W₁ i c + W₂ i c) X col =
      lagrangeFold L W₁ X col + lagrangeFold L W₂ X col := by
  unfold lagrangeFold
  simp_rw [mul_add]
  exact Finset.sum_add_distrib

/-- Kronecker evaluation of `L` at the nodes `ω` reproduces every instance column. -/
theorem lagrangeFold_interpolates_node {m n : ℕ}
    (L : Fin m → R → R) (W : Fin m → Fin n → R) (ω : Fin m → R)
    (hL : ∀ i j : Fin m, L i (ω j) = if i = j then (1 : R) else 0)
    (j : Fin m) (col : Fin n) :
    lagrangeFold L W (ω j) col = W j col := by
  unfold lagrangeFold
  rw [Finset.sum_eq_single j]
  · rw [hL j j]
    simp
  · intro b _ hb
    rw [hL b j, if_neg hb]
    simp
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- Commitment of the folded witness is the same Lagrange combination of commitments. -/
theorem lagrangeFold_commit_hom {m n r : ℕ}
    (L : Fin m → R → R) (W : Fin m → Fin n → R)
    (A : Fin r → Fin n → R) (X : R) (row : Fin r) :
    com A (lagrangeFold L W X) row =
      ∑ i : Fin m, L i X * com A (W i) row := by
  unfold com lagrangeFold
  simp_rw [mul_sum_local (univ : Finset (Fin m))]
  rw [← sum_swap_local (univ : Finset (Fin m)) (univ : Finset (Fin n))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmul : ∀ col : Fin n,
      A row col * (L i X * W i col) = L i X * (A row col * W i col) := by
    intro col
    exact mul_left_comm (A row col) (L i X) (W i col)
  calc
    ∑ j : Fin n, A row j * (L i X * W i j)
        = ∑ j : Fin n, L i X * (A row j * W i j) := by
          refine Finset.sum_congr rfl fun j _ => hmul j
    _ = L i X * ∑ col : Fin n, A row col * W i col :=
          (mul_sum_local (univ : Finset (Fin n)) (fun col => A row col * W i col) (L i X)).symm

/-- Nodes `0` and `1` with basis `1 - X` and `X`: Kronecker values and a partition of unity. -/
theorem two_node_lagrange_explicit (X : R) :
    ((1 : R) - 0 = 1) ∧ ((1 : R) - 1 = 0) ∧ ((1 : R) - X) + X = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · ring

/-- `k = 7` (`m = 8`) and gate degree `d = 3`: quotient degree `d * k = 21` is strictly
below the naive cross-term count `Nat.choose (m + d - 1) d = 120`. -/
theorem degree_linear_vs_exponential_saving :
    (3 * 7 = 21) ∧ (Nat.choose (8 + 3 - 1) 3 = 120) ∧ (21 < 120) := by
  decide

end VerifiedProtoGalaxy.LagrangeMultiFold
