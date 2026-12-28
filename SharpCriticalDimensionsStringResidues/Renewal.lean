/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Positivity of a sequence given by a recursion

Let `d_0 = 1` and `l d_l = ∑_{1 ≤ i ≤ l} e_i d_{l-i}` for `1 ≤ l ≤ K`. The theorem `renewal_pos` gives `d_K > 0` if, for some
`R > 0`, the numbers `e_i R^i` with `1 ≤ i ≤ K` are at least `P_i - η`, where the `P_i ≥ 0` have total mass at least `K` and
tails at most `A / (1 + j)`, and `η` is small in the sense of its last hypothesis. The coefficients `e_i` may be negative.
This replaces the estimates for the high spins in the written proof.
-/

@[expose] public section

namespace SharpCriticalDimensionsStringResidues

open Finset

/-- One step of the induction in `renewal_pos`: `a` is the rescaled sequence `d_l R^l`. -/
theorem renewal_step {a p P : ℕ → ℝ} {K M l C : ℕ} {η A : ℝ} (hη : 0 ≤ η) (hl : 1 ≤ l) (hlK : l ≤ K)
    (hrec : (l : ℝ) * a l = ∑ i ∈ Icc 1 l, p i * a (l - i))
    (hP : ∀ i, 0 ≤ P i) (hpP : ∀ i, 1 ≤ i → i ≤ K → P i - η ≤ p i)
    (hmass : (K : ℝ) ≤ ∑ i ∈ Icc 1 M, P i)
    (htail : ∀ j : ℕ, 1 ≤ j → (1 + (j : ℝ)) * ∑ i ∈ Ioc j M, P i ≤ A)
    (hC : A + (K + 1) * (K * η * (K + 1) ^ C) ≤ C * (P 1 - K * η * (K + 1) ^ C))
    (hP1 : K * η * (K + 1) ^ C ≤ P 1)
    (ih : ∀ l' < l, 0 < a l' ∧ ∀ j ≤ l', a (l' - j) ≤ (1 + (j : ℝ)) ^ C * a l')
    {j : ℕ} (hj : 1 ≤ j) (hjl : j ≤ l) : a (l - j) ≤ (1 + (j : ℝ)) ^ C * a l := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hlK' : (l : ℝ) ≤ K := by exact_mod_cast hlK
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have ha1 : 0 < a (l - 1) := (ih (l - 1) (by omega)).1
  have ha0 : 0 < a (l - j) := (ih (l - j) (by omega)).1
  set η' := K * η * (K + 1) ^ C with hη'
  have hη'0 : 0 ≤ η' := by positivity
  -- all earlier values are at most a power of `K + 1` times the last one
  have hprev : ∀ i ∈ Icc 1 l, a (l - i) ≤ (K + 1 : ℝ) ^ C * a (l - 1) := by
    intro i hi
    rw [mem_Icc] at hi
    have := (ih (l - 1) (by omega)).2 (i - 1) (by omega)
    rw [show l - 1 - (i - 1) = l - i by omega] at this
    refine this.trans ?_
    have h2 : (1 : ℝ) + ((i - 1 : ℕ) : ℝ) ≤ K + 1 := by
      have : ((i - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : i - 1 ≤ K)
      linarith
    gcongr
  have hnn : ∀ i ∈ Icc 1 l, 0 ≤ a (l - i) := fun i hi =>
    (ih (l - i) (by rw [mem_Icc] at hi; omega)).1.le
  have h1 : ∑ i ∈ Icc 1 l, P i * a (l - i) - η' * a (l - 1) ≤ l * a l := by
    rw [hrec]
    have h2 : ∑ i ∈ Icc 1 l, (P i * a (l - i) - η * ((K + 1 : ℝ) ^ C * a (l - 1))) ≤
        ∑ i ∈ Icc 1 l, p i * a (l - i) := by
      refine sum_le_sum fun i hi => ?_
      have h3 := mul_le_mul_of_nonneg_right (hpP i (mem_Icc.1 hi).1 ((mem_Icc.1 hi).2.trans hlK)) (hnn i hi)
      have h4 := mul_le_mul_of_nonneg_left (hprev i hi) hη
      linarith
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel] at h2
    refine le_trans (sub_le_sub_left ?_ _) h2
    rw [hη']
    have : (l : ℝ) * (η * ((K + 1) ^ C * a (l - 1))) ≤ K * (η * ((K + 1) ^ C * a (l - 1))) := by gcongr
    linarith
  -- keep the first `j` terms and compare each with `a (l - j)`
  set b := a (l - j) / (1 + (j : ℝ)) ^ C with hb
  have hb0 : 0 < b := by positivity
  have h2 : ∑ i ∈ Icc 1 j, P i * a (l - i) ≤ ∑ i ∈ Icc 1 l, P i * a (l - i) :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hjl) fun i hi _ =>
      mul_nonneg (hP i) (hnn i hi)
  have hcmp : ∀ i ∈ Icc 1 j, a (l - j) ≤ (1 + ((j - i : ℕ) : ℝ)) ^ C * a (l - i) := by
    intro i hi
    rw [mem_Icc] at hi
    have := (ih (l - i) (by omega)).2 (j - i) (by omega)
    rwa [show l - i - (j - i) = l - j by omega] at this
  have h3 : ∀ i ∈ Icc 1 j, b ≤ a (l - i) := by
    intro i hi
    rw [hb, div_le_iff₀ (by positivity), mul_comm]
    refine (hcmp i hi).trans ?_
    have : ((j - i : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j i
    have := hnn i (Icc_subset_Icc_right hjl hi)
    gcongr
  have h4 : b * (1 + C / (1 + j)) ≤ a (l - 1) := by
    have h5 := hcmp 1 (mem_Icc.2 ⟨le_rfl, hj⟩)
    rw [Nat.cast_sub hj, Nat.cast_one, add_sub_cancel] at h5
    have h6 : 1 + (C : ℝ) / (1 + j) ≤ ((1 + j) / j) ^ C := by
      have h0 : (0 : ℝ) < 1 / j := by positivity
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / j by linarith) C
      calc 1 + (C : ℝ) / (1 + j) ≤ 1 + C * (1 / j) := by
            rw [div_eq_mul_one_div]; gcongr; linarith
        _ ≤ (1 + 1 / j) ^ C := this
        _ = _ := by congr 1; field_simp; ring
    calc b * (1 + C / (1 + j)) ≤ b * ((1 + j) / j) ^ C := by gcongr
      _ = a (l - j) / j ^ C := by rw [hb, div_pow]; field_simp
      _ ≤ _ := by rw [div_le_iff₀ (by positivity), mul_comm]; exact h5
  have h5 : b * ∑ i ∈ Icc 1 j, P i + P 1 * (a (l - 1) - b) ≤ ∑ i ∈ Icc 1 j, P i * a (l - i) := by
    rw [mul_sum, ← add_sum_erase _ _ (mem_Icc.2 ⟨le_rfl, hj⟩),
      ← add_sum_erase (Icc 1 j) (fun i => P i * a (l - i)) (mem_Icc.2 ⟨le_rfl, hj⟩)]
    have : ∑ i ∈ (Icc 1 j).erase 1, b * P i ≤ ∑ i ∈ (Icc 1 j).erase 1, P i * a (l - i) :=
      sum_le_sum fun i hi => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (h3 i (mem_of_mem_erase hi)) (hP i)
    linarith
  have h6 : (K : ℝ) - ∑ i ∈ Ioc j M, P i ≤ ∑ i ∈ Icc 1 j, P i := by
    rw [sub_le_iff_le_add]
    refine hmass.trans ?_
    rw [← sum_union (disjoint_left.2 fun x hx hx' => by
      rw [mem_Icc] at hx; rw [mem_Ioc] at hx'; omega)]
    exact sum_le_sum_of_subset_of_nonneg (fun x hx => by
      rw [mem_Icc] at hx; rw [mem_union, mem_Icc, mem_Ioc]; omega) fun i _ _ => hP i
  have h7 : (P 1 - η') * (b * (C / (1 + j))) ≤ (P 1 - η') * (a (l - 1) - b) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h8 : ∑ i ∈ Ioc j M, P i + η' ≤ (P 1 - η') * (C / (1 + j)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have h9 := htail j hj
    have : (j : ℝ) + 1 ≤ K + 1 := by
      have : (j : ℝ) ≤ K := by exact_mod_cast hjl.trans hlK
      linarith
    have := mul_le_mul_of_nonneg_right this hη'0
    linarith
  have h9 : b * K ≤ l * a l := by
    have h10 := mul_le_mul_of_nonneg_left h8 hb0.le
    have h11 := mul_le_mul_of_nonneg_left h6 hb0.le
    linarith
  have h10 : b ≤ a l := by
    have : l * b ≤ l * a l := le_trans (by rw [mul_comm]; gcongr) h9
    exact le_of_mul_le_mul_left this hl0
  rwa [hb, div_le_iff₀ (by positivity), mul_comm] at h10

/-- The criterion that is applied to the recursion of `monicCoeff_gridProd_pos`. -/
theorem renewal_pos {d e P : ℕ → ℝ} {K M C : ℕ} {R η A : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hA : 0 ≤ A)
    (h0 : d 0 = 1) (hrec : ∀ l, 1 ≤ l → l ≤ K → (l : ℝ) * d l = ∑ i ∈ Icc 1 l, e i * d (l - i))
    (hP : ∀ i, 0 ≤ P i) (hpP : ∀ i, 1 ≤ i → i ≤ K → P i - η ≤ e i * R ^ i)
    (hmass : (K : ℝ) ≤ ∑ i ∈ Icc 1 M, P i)
    (htail : ∀ j : ℕ, 1 ≤ j → (1 + (j : ℝ)) * ∑ i ∈ Ioc j M, P i ≤ A)
    (hC : A + (K + 1) * (K * η * (K + 1) ^ C) ≤ C * (P 1 - K * η * (K + 1) ^ C)) : 0 < d K := by
  have hP1 : K * η * (K + 1) ^ C ≤ P 1 := by
    have h1 : 0 ≤ (C : ℝ) * (P 1 - K * η * (K + 1) ^ C) := le_trans (by positivity) hC
    rcases Nat.eq_zero_or_pos C with rfl | h
    · have : (K : ℝ) * η * (K + 1) ^ 0 ≤ 0 := by
        have h2 : A + (K + 1) * (K * η * (K + 1) ^ 0) ≤ 0 := by simpa using hC
        have h3 : 0 ≤ K * (K * η * (K + 1) ^ 0) := by positivity
        linarith
      exact this.trans (hP 1)
    · have : (0 : ℝ) < C := by exact_mod_cast h
      linarith [nonneg_of_mul_nonneg_right h1 this]
  have key : ∀ l, l ≤ K → 0 < d l * R ^ l ∧
      ∀ j ≤ l, d (l - j) * R ^ (l - j) ≤ (1 + (j : ℝ)) ^ C * (d l * R ^ l) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro hl
      rcases Nat.eq_zero_or_pos l with rfl | hl0
      · refine ⟨by simp [h0], fun j hj => ?_⟩
        obtain rfl : j = 0 := by omega
        simp
      · have hstep : ∀ j, 1 ≤ j → j ≤ l →
            d (l - j) * R ^ (l - j) ≤ (1 + (j : ℝ)) ^ C * (d l * R ^ l) := fun j hj hjl =>
          renewal_step (a := fun l => d l * R ^ l) (p := fun i => e i * R ^ i) hη hl0 hl
            (by
              rw [← mul_assoc, hrec l hl0 hl, sum_mul]
              refine sum_congr rfl fun i hi => ?_
              have : R ^ l = R ^ i * R ^ (l - i) := by
                rw [← pow_add, Nat.add_sub_cancel' (mem_Icc.1 hi).2]
              rw [this]; ring) hP hpP hmass htail hC hP1
            (fun l' hl' => ih l' hl' (by omega)) hj hjl
        have hpos : 0 < d l * R ^ l := by
          have h1 := hstep 1 le_rfl hl0
          have h2 := (ih (l - 1) (by omega) (by omega)).1
          exact pos_of_mul_pos_right (h2.trans_le h1) (by positivity)
        refine ⟨hpos, fun j hj => ?_⟩
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp
        · exact hstep j hj0 hj
  exact pos_of_mul_pos_left (key K le_rfl).1 (by positivity)

end SharpCriticalDimensionsStringResidues
