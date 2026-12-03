import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1

namespace OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R2

open RamanujanTau

/-- The Hecke relation forbids two consecutive nonzero coefficients along a zero prime. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → τ p = 0 →
  ∀ n : ℕ, 0 < n → τ n ≠ 0 → τ (p*n) = 0

/-- The zeros occupy an arbitrarily small fraction of arbitrarily long initial intervals. -/
def H2 : Prop := ∀ k B : ℕ, ∃ N : ℕ, B ≤ N ∧
  k * ((Finset.Ioc 0 N).filter fun n => τ n = 0).card < N

/-- Multiplication by the zero prime injects the complementary set at N
into the zero set at pN. -/
theorem zero_count_bound (hpair : H1) {p : ℕ} (hp : p.Prime) (hz : τ p = 0) (N : ℕ) :
    N ≤ ((Finset.Ioc 0 N).filter fun n => τ n = 0).card + ((Finset.Ioc 0 (p*N)).filter fun n => τ n = 0).card := by
  classical
  let s := Finset.Ioc 0 N
  have hi : (s.filter fun n => τ n ≠ 0).card ≤ ((Finset.Ioc 0 (p*N)).filter fun n => τ n = 0).card := by
    apply Finset.card_le_card_of_injOn (p * ·)
    · intro n hn
      obtain ⟨hm, hnz⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn, hN⟩ := Finset.mem_Ioc.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨Nat.mul_pos hp.pos hn, Nat.mul_le_mul_left p hN⟩, hpair p hp hz n hn hnz⟩
    · exact (mul_right_injective₀ hp.ne_zero).injOn
  have h := Finset.card_filter_add_card_filter_not (s := s) (fun n => τ n = 0)
  change ((Finset.Ioc 0 N).filter fun n => τ n = 0).card + _ = _ at h
  rw [show s.card = N by simp [s]] at h
  exact h.symm.trans_le (Nat.add_le_add_left hi _)

theorem main : H1 → H2 → OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro hpair hsparse p hp _ _ _ hz
  classical
  obtain ⟨N, hN, hsmall⟩ := hsparse (4*p) p
  let Z := ((Finset.Ioc 0 N).filter fun n => τ n = 0).card
  have mono (a b : ℕ) (hab : a ≤ b) :
      ((Finset.Ioc 0 a).filter fun n => τ n = 0).card ≤
      ((Finset.Ioc 0 b).filter fun n => τ n = 0).card := by
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hm, hz'⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Finset.mem_Ioc.mp hm).1, (Finset.mem_Ioc.mp hm).2.trans hab⟩, hz'⟩
  have hbound := zero_count_bound hpair hp hz (N/p)
  have hq : N/p ≤ 2*Z := by
    have h₁ := mono (N/p) N (Nat.div_le_self N p)
    have h₂ := mono (p*(N/p)) N (Nat.mul_div_le N p)
    dsimp only [Z]
    omega
  have hpos : 1 ≤ N/p := (Nat.one_le_div_iff hp.pos).2 hN
  have hn : N < 4*p*Z := calc
    N < p*(N/p+1) := by
      have hr := Nat.mod_lt N hp.pos
      have he := Nat.mod_add_div N p
      rw [Nat.mul_add_one]
      omega
    _ ≤ p*(2*(N/p)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ p*(2*(2*Z)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq)
    _ = 4*p*Z := by ring
  exact (Nat.lt_asymm hsmall hn)

end OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R2
