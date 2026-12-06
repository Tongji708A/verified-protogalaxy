import Mathlib.Tactic.Ring

/-!
ProtoGalaxy special-soundness extractors (Eagen–Gabizon, ePrint 2023/1106).
`F(X) = e₀ + F₁ X + F₂ X²` obeys `F(0) = e₀`; the next error is `F(α)`.
Sampling `α` before `(F₁, F₂)` lets a prover set `F(α)` to any target.
-/

namespace VerifiedProtoGalaxy.ProtoGalaxyExtractor

variable {R : Type*} [CommRing R]

theorem mul_unit_diff_eq_zero (u d x : R) (hu : u * d = 1) (hdx : d * x = 0) : x = 0 := by
  calc
    x = (u * d) * x := by rw [hu, one_mul]
    _ = u * (d * x) := by rw [mul_assoc]
    _ = u * 0 := by rw [hdx]
    _ = 0 := mul_zero u

theorem protogalaxy_deg2_three_gamma_extractor
    (R0 R1 R2 γ0 γ1 γ2 u01 u02 u12 : R)
    (h0 : R0 + γ0 * R1 + γ0 ^ 2 * R2 = 0)
    (h1 : R0 + γ1 * R1 + γ1 ^ 2 * R2 = 0)
    (h2 : R0 + γ2 * R1 + γ2 ^ 2 * R2 = 0)
    (hu01 : u01 * (γ1 - γ0) = 1)
    (hu02 : u02 * (γ2 - γ0) = 1)
    (hu12 : u12 * (γ2 - γ1) = 1) :
    R2 = 0 ∧ R1 = 0 ∧ R0 = 0 := by
  have h10 : R1 + (γ0 + γ1) * R2 = 0 := by
    apply mul_unit_diff_eq_zero u01 (γ1 - γ0)
    · exact hu01
    · rw [show (γ1 - γ0) * (R1 + (γ0 + γ1) * R2)
          = (R0 + γ1 * R1 + γ1 ^ 2 * R2) - (R0 + γ0 * R1 + γ0 ^ 2 * R2) by ring,
        h1, h0, sub_self]
  have h20 : R1 + (γ0 + γ2) * R2 = 0 := by
    apply mul_unit_diff_eq_zero u02 (γ2 - γ0)
    · exact hu02
    · rw [show (γ2 - γ0) * (R1 + (γ0 + γ2) * R2)
          = (R0 + γ2 * R1 + γ2 ^ 2 * R2) - (R0 + γ0 * R1 + γ0 ^ 2 * R2) by ring,
        h2, h0, sub_self]
  have hR2 : R2 = 0 := by
    apply mul_unit_diff_eq_zero u12 (γ2 - γ1)
    · exact hu12
    · rw [show (γ2 - γ1) * R2
          = (R1 + (γ0 + γ2) * R2) - (R1 + (γ0 + γ1) * R2) by ring, h20, h10, sub_self]
  have hR1 : R1 = 0 := by rw [hR2, mul_zero, add_zero] at h10; exact h10
  have hR0 : R0 = 0 := by
    rw [hR1, hR2, mul_zero, add_zero, mul_zero, add_zero] at h0; exact h0
  exact ⟨hR2, hR1, hR0⟩

theorem protogalaxy_witness_two_gamma_extractor
    (w0 w1 γ0 γ1 W_a W_b u01 : R)
    (hWa : W_a = (1 - γ0) * w0 + γ0 * w1)
    (hWb : W_b = (1 - γ1) * w0 + γ1 * w1)
    (hu01 : u01 * (γ1 - γ0) = 1) :
    w1 - w0 = u01 * (W_b - W_a)
      ∧ w0 = W_a - γ0 * u01 * (W_b - W_a)
      ∧ w1 = W_a + (1 - γ0) * u01 * (W_b - W_a) := by
  have hgap : (γ1 - γ0) * (w1 - w0) - (W_b - W_a) = 0 := by
    rw [hWb, hWa]
    ring
  have hdelta : w1 - w0 = u01 * (W_b - W_a) := by
    have hprod : (γ1 - γ0) * (w1 - w0) = W_b - W_a := sub_eq_zero.mp hgap
    calc
      w1 - w0 = (u01 * (γ1 - γ0)) * (w1 - w0) := by rw [hu01, one_mul]
      _ = u01 * ((γ1 - γ0) * (w1 - w0)) := by rw [mul_assoc]
      _ = u01 * (W_b - W_a) := by rw [hprod]
  have hw0 : w0 = W_a - γ0 * u01 * (W_b - W_a) := by
    have hshift : W_a = w0 + γ0 * (w1 - w0) := by
      rw [hWa]
      ring
    calc
      w0 = W_a - γ0 * (w1 - w0) := by rw [hshift]; ring
      _ = W_a - γ0 * (u01 * (W_b - W_a)) := by rw [hdelta]
      _ = W_a - γ0 * u01 * (W_b - W_a) := by rw [← mul_assoc]
  have hw1 : w1 = W_a + (1 - γ0) * u01 * (W_b - W_a) := by
    calc
      w1 = w0 + (w1 - w0) := by ring
      _ = (W_a - γ0 * u01 * (W_b - W_a)) + (w1 - w0) := by rw [hw0]
      _ = (W_a - γ0 * u01 * (W_b - W_a)) + u01 * (W_b - W_a) := by rw [hdelta]
      _ = W_a + (1 - γ0) * u01 * (W_b - W_a) := by ring
  exact ⟨hdelta, hw0, hw1⟩

theorem fiat_shamir_unhashed_F_grinding_attack
    (e_0 e_target α inv_α F_1 F_2 : R)
    (hα : α * inv_α = 1)
    (hF1 : F_1 = inv_α * (e_target - e_0))
    (hF2 : F_2 = 0) :
    e_0 + F_1 * 0 + F_2 * 0 ^ 2 = e_0
      ∧ e_0 + F_1 * α + F_2 * α ^ 2 = e_target := by
  constructor
  · rw [hF2, zero_mul, add_zero, mul_zero, add_zero]
  · rw [hF2, hF1, zero_mul, add_zero]
    calc
      e_0 + inv_α * (e_target - e_0) * α
          = e_0 + (e_target - e_0) * (inv_α * α) := by ring
      _ = e_0 + (e_target - e_0) * (α * inv_α) := by rw [mul_comm inv_α α]
      _ = e_0 + (e_target - e_0) * 1 := by rw [hα]
      _ = e_target := by ring

theorem hashed_F_two_alpha_prevents_forgery
    (e_0 F_1 e_true_0 F_true_1 α_0 α_1 u : R)
    (h0 : e_0 + F_1 * α_0 = e_true_0 + F_true_1 * α_0)
    (h1 : e_0 + F_1 * α_1 = e_true_0 + F_true_1 * α_1)
    (hu : u * (α_1 - α_0) = 1) :
    F_1 = F_true_1 ∧ e_0 = e_true_0 := by
  have hdiff : (α_1 - α_0) * (F_1 - F_true_1) = 0 := by
    have hsub : (e_0 + F_1 * α_1) - (e_0 + F_1 * α_0)
        = (e_true_0 + F_true_1 * α_1) - (e_true_0 + F_true_1 * α_0) := by
      rw [h1, h0]
    have hring : (α_1 - α_0) * (F_1 - F_true_1)
        = ((e_0 + F_1 * α_1) - (e_0 + F_1 * α_0))
          - ((e_true_0 + F_true_1 * α_1) - (e_true_0 + F_true_1 * α_0)) := by ring
    rw [hring, hsub, sub_self]
  have hF : F_1 = F_true_1 := sub_eq_zero.mp (mul_unit_diff_eq_zero u (α_1 - α_0) _ hu hdiff)
  have he : e_0 - e_true_0 = 0 := by
    have hring : e_0 - e_true_0
        = (e_0 + F_1 * α_0) - (e_true_0 + F_true_1 * α_0) := by
      rw [hF]
      ring
    rw [hring, h0, sub_self]
  exact ⟨hF, sub_eq_zero.mp he⟩

end VerifiedProtoGalaxy.ProtoGalaxyExtractor
