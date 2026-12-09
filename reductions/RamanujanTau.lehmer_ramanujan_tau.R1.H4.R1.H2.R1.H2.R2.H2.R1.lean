import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2

/-!
A possible prime zero must pass the divisor-sum congruences modulo 64, 5,
and 7. The Chinese remainder theorem combines the first two with the original
progression. The first two integers left below 3316799 are composite.
-/

namespace OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2_H2_R1

open RamanujanTau

/-- The congruences and the two composite candidates restrict all possible zeros. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 1857407 ≤ p → p % 66336 = 66335 →
  τ p = 0 → 3316799 ≤ p ∧ p % 663360 = 663359 ∧
    (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)

/-- Nonvanishing on the remaining primes whose coefficient is zero modulo 23. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 3316799 ≤ p → p % 663360 = 663359 →
  (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) → (τ p : ZMod 23) = 0 → τ p ≠ 0

theorem main : H1 → H2 → OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2.H2 := by
  intro hsieve hremaining p hp hlo hr hz
  obtain ⟨hlo', hr', h7⟩ := hsieve p hp hlo hr hz
  exact hremaining p hp hlo' hr' h7 (by simp [hz]) hz

end OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2_H2_R1
