import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2

/- The congruences modulo 512, 25, 7 and 9 restrict a possible prime zero.
Euclidean subtraction evaluates the divisor convolution modulo 25 and 2048.
The modulus-nine condition comes from the logarithmic derivative of Delta
and the square of the weight-four Eisenstein series. -/

namespace OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2_H2_R1

open RamanujanTau

/-- The congruences and the small residue classes restrict all possible zeros. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 1857407 ≤ p → p % 66336 = 66335 →
  τ p = 0 → 557222399 ≤ p ∧ p % 79603200 = 79603199 ∧
    (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)

/-- Nonvanishing on the remaining primes whose coefficient is zero modulo 23. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 557222399 ≤ p → p % 79603200 = 79603199 →
  (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) → (τ p : ZMod 23) = 0 → τ p ≠ 0

theorem main : H1 → H2 → OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2.H2 := by
  intro hsieve hremaining p hp hlo hr hz
  obtain ⟨hlo', hr', h7⟩ := hsieve p hp hlo hr hz
  exact hremaining p hp hlo' hr' h7 (by simp [hz]) hz

end OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2_H2_R1
