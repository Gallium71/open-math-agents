import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1

/-!
At the first time the coefficient falls below one, each preceding odd step
contributes at most one third to the normalized affine correction. The integer
bound in `prefix_bound` therefore grows linearly with the number of odd steps.

Rozier and Terracol, *Paradoxical behavior in Collatz sequences*, Lemma B.1,
bound the absolute difference of the two powers below by (2.56)^o / 2 for
o > 12. This implies H1 eventually since 2.56 > 5/2.
https://arxiv.org/html/2502.00948v5#A2

Together the two bounds restrict a possible starting value to
n ≤ (o/3)(6/5)^o at the first coefficient crossing. H2 asks for descent only
in that range and below the parity modulus. The large-start restriction in
the parent absorbs the finitely many small exponents in H1.
-/

-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R1.H2.R2 of step CollatzConjecture.collatz_conjecture.R1.H1.R1.H2.R1.H2
-- Credit: @Gallium71

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R2

open CollatzConjecture

/-- A separation estimate for powers of two just above a power of three. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ o ≥ T, ∀ e : ℕ, 3 ^ o < 2 ^ e → 5 ^ o ≤ 2 ^ o * (2 ^ e - 3 ^ o)

/-- At the first coefficient crossing, only starts below the parity modulus
and below the linear bound on the additive correction need be considered. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
        239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
        511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
        767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    let x := fun j : ℕ => collatzStep^[j] n
    let e := fun j : ℕ => ((Finset.range j).filter (fun i => x i % 2 = 0)).card
    let o := fun j : ℕ => ((Finset.range j).filter (fun i => x i % 2 = 1)).card
    ∀ s : ℕ, (∀ j < s, 2 ^ e j ≤ 3 ^ o j) → 3 ^ o s < 2 ^ e s →
      n < 2 ^ e s → 3 * 5 ^ o s * n ≤ 6 ^ o s * o s →
      3 * (2 ^ e s - 3 ^ o s) * n ≤ 3 ^ o s * o s →
      x s < n

/-- Before the first coefficient crossing, the normalized additive error
increases by at most one third at an odd step and stays fixed at an even step. -/
theorem prefix_bound (x e o : ℕ → ℕ) (he0 : e 0 = 0) (ho0 : o 0 = 0)
    (step : ∀ i, (2 * x (i+1) = x i ∧ e (i+1) = e i + 1 ∧ o (i+1) = o i) ∨
      (x (i+1) = 3 * x i + 1 ∧ e (i+1) = e i ∧ o (i+1) = o i + 1)) :
    ∀ s, (∀ i < s, 2 ^ e i ≤ 3 ^ o i) →
      3 * 2 ^ e s * x s ≤ 3 ^ o s * (3 * x 0 + o s) := by
  intro s
  induction s with
  | zero => simp [he0, ho0]
  | succ s ih =>
    intro h
    have prev := ih (fun i hi => h i (by omega))
    have coeff := h s (by omega)
    rcases step s with ⟨hx, he, ho⟩ | ⟨hx, he, ho⟩
    · rw [he, ho, pow_succ]
      calc
        3 * (2 ^ e s * 2) * x (s+1) = 3 * 2 ^ e s * (2 * x (s+1)) := by ring
        _ = 3 * 2 ^ e s * x s := by rw [hx]
        _ ≤ _ := prev
    · rw [he, ho, hx, pow_succ]
      calc
        3 * 2 ^ e s * (3 * x s + 1) =
          3 * (3 * 2 ^ e s * x s) + 3 * 2 ^ e s := by ring
        _ ≤ 3 * (3 ^ o s * (3 * x 0 + o s)) + 3 * 3 ^ o s := by omega
        _ = _ := by ring

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1.H2 := by
  classical
  rintro ⟨T, separate⟩ ⟨B, small⟩
  let M := max 1000000000 (max B (3 ^ T * T + 1))
  refine ⟨M, le_max_left _ _, ?_⟩
  intro n t hn hr stay
  let x := fun j : ℕ => collatzStep^[j] n
  let e := fun j : ℕ => ((Finset.range j).filter (fun i => x i % 2 = 0)).card
  let o := fun j : ℕ => ((Finset.range j).filter (fun i => x i % 2 = 1)).card
  change 47468 ≤ o t → 75235 ≤ e t → 122703 ≤ t → _ → _ →
    3 ^ o t < 2 ^ e t → _ → False
  intro _ _ _ _ _ hcontract _
  have ex : ∃ i, 3 ^ o i < 2 ^ e i := ⟨t, hcontract⟩
  let s := Nat.find ex
  have cross : 3 ^ o s < 2 ^ e s := Nat.find_spec ex
  have before : ∀ i < s, 2 ^ e i ≤ 3 ^ o i := fun i hi => Nat.le_of_not_gt (Nat.find_min ex hi)
  have hst : s ≤ t := Nat.find_min' ex hcontract
  have lower : n ≤ x s := stay s hst
  have steps (i : ℕ) :
      (2 * x (i+1) = x i ∧ e (i+1) = e i + 1 ∧ o (i+1) = o i) ∨
      (x (i+1) = 3 * x i + 1 ∧ e (i+1) = e i ∧ o (i+1) = o i + 1) := by
    have iter : x (i+1) = collatzStep (x i) := Function.iterate_succ_apply' _ _ _
    by_cases even : Even (x i)
    · have h0 : x i % 2 = 0 := Nat.even_iff.mp even
      have h1 : x i % 2 ≠ 1 := by omega
      left
      refine ⟨?_, ?_, ?_⟩
      · rw [iter, collatzStep, if_pos even]
        omega
      · simp [e, Finset.range_add_one, Finset.filter_insert, h0]
      · simp [o, Finset.range_add_one, Finset.filter_insert, h1]
    · have h0 : x i % 2 ≠ 0 := fun h => even (Nat.even_iff.mpr h)
      have h1 : x i % 2 = 1 := by omega
      right
      refine ⟨?_, ?_, ?_⟩
      · rw [iter, collatzStep, if_neg even]
      · simp [e, Finset.range_add_one, Finset.filter_insert, h0]
      · simp [o, Finset.range_add_one, Finset.filter_insert, h1]
  have upper := prefix_bound x e o (by simp [e]) (by simp [o]) steps s before
  have hx0 : x 0 = n := rfl
  rw [hx0] at upper
  have scaled := (Nat.mul_le_mul_left (3 * 2 ^ e s) lower).trans upper
  have splitPow : 3 * 2 ^ e s * n =
      3 * (2 ^ e s - 3 ^ o s) * n + 3 * 3 ^ o s * n := by
    calc
      _ = 3 * ((2 ^ e s - 3 ^ o s) + 3 ^ o s) * n := by rw [Nat.sub_add_cancel cross.le]
      _ = _ := by ring
  have bound : 3 * (2 ^ e s - 3 ^ o s) * n ≤ 3 ^ o s * o s := by
    nlinarith only [scaled, splitPow]
  have gapPos : 0 < 3 * (2 ^ e s - 3 ^ o s) := by omega
  have smallExp : T ≤ o s := by
    by_contra! h
    have smallN := (Nat.le_mul_of_pos_left n gapPos).trans bound
    have smallPower := Nat.pow_le_pow_right (by decide : 0 < 3) h.le
    have hbad := smallN.trans (Nat.mul_le_mul smallPower h.le)
    dsimp [M] at hn
    omega
  have sep := separate (o s) smallExp (e s) cross
  have newBound : 3 * 5 ^ o s * n ≤ 6 ^ o s * o s := calc
    _ ≤ 3 * (2 ^ o s * (2 ^ e s - 3 ^ o s)) * n := by gcongr
    _ = 2 ^ o s * (3 * (2 ^ e s - 3 ^ o s) * n) := by ring
    _ ≤ 2 ^ o s * (3 ^ o s * o s) := Nat.mul_le_mul_left _ bound
    _ = _ := by rw [← mul_assoc, ← mul_pow]; rfl
  have twoPower : 2 ^ o s ≤ 2 ^ e s - 3 ^ o s := by
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ o s) _ (by positivity)
    calc
      2 ^ o s * 2 ^ o s = 4 ^ o s := by rw [← mul_pow]; rfl
      _ ≤ 5 ^ o s := Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := sep
  have oddLt : o s < 2 ^ o s := Nat.lt_two_pow_self
  have hg : o s < 3 * (2 ^ e s - 3 ^ o s) := by omega
  have hnMod : n < 2 ^ e s := by
    by_contra! h
    have hbig : 3 ^ o s * o s < 3 * (2 ^ e s - 3 ^ o s) * n := calc
      _ = o s * 3 ^ o s := Nat.mul_comm _ _
      _ < 3 * (2 ^ e s - 3 ^ o s) * 3 ^ o s :=
        Nat.mul_lt_mul_of_pos_right hg (by positivity)
      _ ≤ _ := Nat.mul_le_mul_left _ (cross.le.trans h)
    omega
  have hB : B ≤ n := by dsimp [M] at hn; omega
  exact (small n hB hr s before cross hnMod newBound bound).not_ge lower

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R2
