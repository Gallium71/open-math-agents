import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2_H2_R1
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-
The weight-twelve Eisenstein identity and parity of a cubic convolution
give the prime coefficient modulo 64. The square of the same divisor series
and the logarithmic derivative give the coefficient modulo 9. The congruences modulo 5 and 7 follow
from the logarithmic derivative of the Euler product and Eisenstein identities.
Euclidean subtraction evaluates the convolution of two fifth-power divisor sums
modulo 25 and 2048. This forces a prime zero to be −1 modulo 25 and 512.
-/

/-
Parts adapted from Dony Zulkarnaen’s MathProof project, copyright 2026 Dony Zulkarnaen,
under the Apache License, Version 2.0 (included below).
Source: https://github.com/picodozbotdoz/math-proof1/tree/a02216a2ee2c4a7586b1de87c0d1873e0fe698a3/MathProof
-/

section

/- Agreement between the analytic and formal Euler products for the modular discriminant. -/

namespace LehmerBridge

open Filter Topology Polynomial UpperHalfPlane
open PowerSeries.WithPiTopology

/-- The same finite polynomial approximates both definitions of the discriminant. -/
noncomputable def truncDelta (N : ℕ) : ℤ[X] :=
  X * ∏ j ∈ Finset.range N, (1 - X ^ (j + 1)) ^ 24

lemma coeff_limit (m : ℕ) :
    Tendsto (fun N => (truncDelta N).coeff m) atTop (𝓝 (RamanujanTau.τ m)) := by
  have h := (hasProd_pnat_iff_hasProd_succ
    (f := fun j : ℕ => (1 - PowerSeries.X ^ j : PowerSeries ℤ) ^ 24)).mp
      RamanujanTau.multipliable.hasProd
  have hP := (tendsto_const_nhds (x := (PowerSeries.X : PowerSeries ℤ))).mul h.tendsto_prod_nat
  have hcoeff := ((continuous_coeff ℤ m).tendsto _).comp hP
  have heq (N : ℕ) : (truncDelta N : PowerSeries ℤ) =
      PowerSeries.X * ∏ j ∈ Finset.range N, (1 - PowerSeries.X ^ (j + 1)) ^ 24 := by
    change Polynomial.coeToPowerSeries.ringHom (truncDelta N) = _
    unfold truncDelta
    rw [map_mul, map_prod]
    simp only [map_pow, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  change Tendsto (fun N => PowerSeries.coeff m _) _ _ at hcoeff
  simpa only [← heq, Polynomial.coeff_coe, RamanujanTau.τ, RamanujanTau.Δ]
    using hcoeff

lemma uniform_fixed (f : ℂ → ℂ) (S : Set ℂ) :
    TendstoLocallyUniformlyOn (fun _ : ℕ => f) f atTop S := by
  intro u hu x hx
  exact ⟨Set.univ, Filter.univ_mem, .of_forall fun _ y _ => refl_mem_uniformity hu⟩

lemma analytic_limit :
    TendstoLocallyUniformlyOn (fun N (z : ℂ) => ((truncDelta N).map (Int.castRingHom ℂ)).eval z)
      (cuspFunction 1 ModularForm.discriminant) atTop (Metric.ball 0 1) := by
  let F := fun (N : ℕ) (z : ℂ) => ∏ j ∈ Finset.range N, (1 - z ^ (j + 1))
  let f := fun z : ℂ => ∏' j : ℕ, (1 - z ^ (j + 1))
  have hc : ContinuousOn f (Metric.ball 0 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have h : TendstoLocallyUniformlyOn F f atTop (Metric.ball 0 1) :=
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  have hpow (k : ℕ) : TendstoLocallyUniformlyOn (fun N z => (F N z)^k)
      (fun z => (f z)^k) atTop (Metric.ball 0 1) := by
    induction k with
    | zero => simpa only [pow_zero] using uniform_fixed (fun _ => 1) (Metric.ball 0 1)
    | succ k ih => simp only [pow_succ]
                   exact ih.mul₀ h (hc.pow k) hc
  have hprod := (uniform_fixed (fun z : ℂ => z) (Metric.ball 0 1)).mul₀
    (hpow 24) continuous_id.continuousOn (hc.pow 24)
  refine (hprod.congr (fun N z _ => ?_)).congr_right ?_
  · change z * (∏ j ∈ Finset.range N, (1 - z ^ (j + 1))) ^ 24 = _
    simp only [truncDelta, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_prod,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Finset.prod_pow]
  · intro z hz
    rw [ModularForm.discriminant_cuspFunction_eqOn hz]
    exact congrArg (z * ·) ((ModularForm.multipliable_one_sub_pow (q := z)
      (by simpa using hz)).tprod_pow 24).symm

lemma derivative_limit {P : ℕ → ℂ[X]} {f : ℂ → ℂ}
    (h : TendstoLocallyUniformlyOn (fun N z => (P N).eval z) f atTop (Metric.ball 0 1))
    (m : ℕ) :
    TendstoLocallyUniformlyOn (fun N z => (Polynomial.derivative^[m] (P N)).eval z)
      (iteratedDeriv m f) atTop (Metric.ball 0 1) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hd := ih.deriv (.of_forall fun N => (Polynomial.derivative^[m] (P N)).differentiableOn)
      Metric.isOpen_ball
    rw [iteratedDeriv_succ]
    refine hd.congr fun N z _ => ?_
    change deriv (fun w => (Polynomial.derivative^[m] (P N)).eval w) z = _
    rw [Polynomial.deriv, Function.iterate_succ_apply']

/-- All Fourier coefficients of the analytic discriminant agree with the formal Euler product,
including the constant coefficient. -/
theorem qExpansion_coeff (m : ℕ) :
    (qExpansion 1 ModularForm.discriminant).coeff m = (RamanujanTau.τ m : ℂ) := by
  have analytic := (derivative_limit analytic_limit m).tendsto_at (Metric.mem_ball_self one_pos)
  have h : Tendsto (fun N => (m.factorial : ℂ) * ((truncDelta N).coeff m : ℂ)) atTop
      (𝓝 (iteratedDeriv m (cuspFunction 1 ModularForm.discriminant) 0)) := by
    simpa only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self, nsmul_eq_mul, Polynomial.coeff_map, Int.coe_castRingHom]
      using analytic
  have hint := ((continuous_of_discreteTopology : Continuous (fun a : ℤ => (a : ℂ))).tendsto
    (RamanujanTau.τ m)).comp (coeff_limit m)
  have heq := tendsto_nhds_unique h (tendsto_const_nhds.mul hint)
  rw [UpperHalfPlane.qExpansion_coeff, heq]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m), one_mul]

end LehmerBridge

end

section

/-
# Ramanujan's weight-12 identity `691 • E₁₂ = 441 • E₄³ + 250 • E₆²`

The space `M₁₂(SL(2, ℤ))` of level-one modular forms of weight 12 is spanned by
`E₄ ^ 3` and `E₆ ^ 2`.  Comparing the first two q-expansion coefficients of the
Eisenstein series `E₁₂` with those of `E₄ ^ 3` and `E₆ ^ 2` (a Sturm-bound
argument) gives Ramanujan's identity

    691 • E₁₂ = 441 • E₄³ + 250 • E₆²,

whose coefficientwise form is the classical source of Ramanujan's congruence
`τ(n) ≡ σ₁₁(n) (mod 691)`.

## Main statements

* `RamanujanWeight12.E12_rel` : `691 • E₁₂ = 441 • E₄³ + 250 • E₆²` in
  `M₁₂(SL(2, ℤ))`.
* `RamanujanWeight12.E12_qExpansion_coeff` : for `n ≥ 1` the coefficient of
  `q ^ n` in the q-expansion of `E₁₂` is `(65520 / 691) • σ₁₁(n)` (this is
  `−2k / B₁₂` with `B₁₂ = −691 / 2730`).

## Implementation notes

`bernoulli 12` is evaluated by chaining the defining recurrence
`bernoulli'_def` from the known values `B₀, …, B₄` (both `decide` and
`norm_num [bernoulli]` on the well-founded definition time out).

## Tags

Eisenstein series, Sturm bound, Ramanujan congruence, Bernoulli numbers
-/

open UpperHalfPlane ModularForm EisensteinSeries ArithmeticFunction

open scoped MatrixGroups

namespace RamanujanWeight12

/- ### The twelfth Bernoulli number

Computed by unfolding the defining recurrence one step at a time; every step
is a fixed rational arithmetic problem for `norm_num`. -/

theorem bernoulli'_five : bernoulli' 5 = 0 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, bernoulli'_four,
    show Nat.choose 5 2 = 10 from by decide]

theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, bernoulli'_four, bernoulli'_five,
    show Nat.choose 6 2 = 15 from by decide,
    show Nat.choose 6 4 = 15 from by decide]

theorem bernoulli'_seven : bernoulli' 7 = 0 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, bernoulli'_four, bernoulli'_five, bernoulli'_six,
    show Nat.choose 7 2 = 21 from by decide,
    show Nat.choose 7 4 = 35 from by decide]

theorem bernoulli'_eight : bernoulli' 8 = -(1 / 30) := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, bernoulli'_four, bernoulli'_five, bernoulli'_six,
    bernoulli'_seven,
    show Nat.choose 8 2 = 28 from by decide,
    show Nat.choose 8 4 = 70 from by decide,
    show Nat.choose 8 6 = 28 from by decide]

theorem bernoulli'_nine : bernoulli' 9 = 0 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, bernoulli'_four, bernoulli'_five, bernoulli'_six,
    bernoulli'_seven, bernoulli'_eight,
    show Nat.choose 9 2 = 36 from by decide,
    show Nat.choose 9 4 = 126 from by decide,
    show Nat.choose 9 6 = 84 from by decide]

theorem bernoulli'_ten : bernoulli' 10 = 5 / 66 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, bernoulli'_four, bernoulli'_five, bernoulli'_six,
    bernoulli'_seven, bernoulli'_eight, bernoulli'_nine,
    show Nat.choose 10 2 = 45 from by decide,
    show Nat.choose 10 4 = 210 from by decide,
    show Nat.choose 10 6 = 210 from by decide,
    show Nat.choose 10 8 = 45 from by decide]

theorem bernoulli'_eleven : bernoulli' 11 = 0 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, bernoulli'_four, bernoulli'_five, bernoulli'_six,
    bernoulli'_seven, bernoulli'_eight, bernoulli'_nine, bernoulli'_ten,
    show Nat.choose 11 2 = 55 from by decide,
    show Nat.choose 11 4 = 330 from by decide,
    show Nat.choose 11 6 = 462 from by decide,
    show Nat.choose 11 8 = 165 from by decide]

theorem bernoulli'_twelve : bernoulli' 12 = -(691 / 2730) := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, bernoulli'_four, bernoulli'_five, bernoulli'_six,
    bernoulli'_seven, bernoulli'_eight, bernoulli'_nine, bernoulli'_ten, bernoulli'_eleven,
    show Nat.choose 12 2 = 66 from by decide,
    show Nat.choose 12 4 = 495 from by decide,
    show Nat.choose 12 6 = 924 from by decide,
    show Nat.choose 12 8 = 495 from by decide,
    show Nat.choose 12 10 = 66 from by decide]

/-- The Bernoulli number `B₁₂ = -691 / 2730`. -/
theorem bernoulli_twelve : bernoulli 12 = -(691 / 2730 : ℚ) := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_twelve]

/-- The Bernoulli number `B₄ = -1 / 30`. -/
theorem bernoulli_four : bernoulli 4 = -(1 / 30 : ℚ) := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  ring

/-- The Bernoulli number `B₆ = 1 / 42`. -/
theorem bernoulli_six : bernoulli 6 = 1 / 42 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_six]

/-- The proof term `3 ≤ 12`, named so that rewrite patterns match syntactically. -/
theorem hk12 : 3 ≤ 12 := by norm_num

/-- The proof term `Even 12`, named so that rewrite patterns match syntactically. -/
theorem hk12even : Even 12 := ⟨6, rfl⟩

/-- The Eisenstein series of weight 12. -/
noncomputable def E₁₂ : ModularForm 𝒮ℒ 12 := E hk12

/-- The coefficient of `q ^ n` in the q-expansion of `E₁₂` is
`(65520 / 691) • σ₁₁(n)` for `n ≥ 1` (and the constant term is `1`). -/
theorem E12_qExpansion_coeff {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 E₁₂).coeff n = (65520 / 691 : ℂ) * (sigma 11 n : ℂ) := by
  have h := E_qExpansion_coeff hk12 hk12even n
  change (qExpansion 1 (E hk12)).coeff n = _
  rw [h, bernoulli_twelve]
  split_ifs with hn0
  · exact absurd hn0 hn
  · push_cast
    norm_num

/-- The coefficient of `q` in the q-expansion of `E₁₂` is `65520 / 691`. -/
theorem E12_qExpansion_coeff_one :
    (qExpansion 1 E₁₂).coeff 1 = (65520 / 691 : ℂ) := by
  rw [E12_qExpansion_coeff one_ne_zero]
  simp

theorem E₄_coeff_zero : (qExpansion 1 (E₄ : ModularForm 𝒮ℒ 4)).coeff 0 = 1 :=
  E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩

theorem E₆_coeff_zero : (qExpansion 1 (E₆ : ModularForm 𝒮ℒ 6)).coeff 0 = 1 :=
  E_qExpansion_coeff_zero (by norm_num) ⟨3, rfl⟩

theorem E12_coeff_zero : (qExpansion 1 E₁₂).coeff 0 = 1 :=
  E_qExpansion_coeff_zero hk12 hk12even

/- ### Ramanujan's identity via the Sturm bound -/

/-- The combination `691 • E₁₂ − 441 • E₄³ − 250 • E₆²` as a modular form of
weight 12 (with `E₄³`, `E₆²` weight-cast from weights `4 * 3`, `6 * 2`). -/
noncomputable def combo : ModularForm 𝒮ℒ 12 :=
  (691 : ℂ) • E₁₂ - (441 : ℂ) • ModularForm.mcast (by decide) (E₄.pow 3)
    - (250 : ℂ) • ModularForm.mcast (by decide) (E₆.pow 2)

lemma qExpansion_sub' (f g : ModularForm 𝒮ℒ 12) :
    qExpansion 1 ((f - g : ModularForm 𝒮ℒ 12)) = qExpansion 1 f - qExpansion 1 g := by
  have h := (ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL 12).map_sub f g
  exact h

lemma qExpansion_smul' (c : ℂ) (f : ModularForm 𝒮ℒ 12) :
    qExpansion 1 ((c • f : ModularForm 𝒮ℒ 12)) = c • qExpansion 1 f :=
  ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c f

lemma combo_qExpansion_eq :
    qExpansion 1 combo = (691 : ℂ) • qExpansion 1 E₁₂
      - (441 : ℂ) • ((qExpansion 1 E₄) * (qExpansion 1 E₄) * (qExpansion 1 E₄))
      - (250 : ℂ) • ((qExpansion 1 E₆) * (qExpansion 1 E₆)) := by
  unfold combo
  rw [qExpansion_sub', qExpansion_sub', qExpansion_smul', qExpansion_smul', qExpansion_smul',
    ModularForm.qExpansion_mcast (by decide) rfl,
    ModularForm.qExpansion_mcast (by decide) rfl,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  simp only [pow_two, pow_three, mul_assoc]

/-- The constant coefficient of the q-expansion of `combo` vanishes:
`691 = 441 + 250`. -/
theorem combo_coeff_zero : (qExpansion 1 combo).coeff 0 = 0 := by
  rw [combo_qExpansion_eq]
  norm_num [PowerSeries.coeff_smul, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    E₄_coeff_zero, E₆_coeff_zero, E12_coeff_zero,
    -PowerSeries.coeff_zero_eq_constantCoeff]

/-- The coefficient of `q` in the q-expansion of `combo` vanishes:
`691 • (65520 / 691) = 441 • 720 + 250 • (-504) = 65520`. -/
theorem combo_coeff_one : (qExpansion 1 combo).coeff 1 = 0 := by
  rw [combo_qExpansion_eq]
  norm_num [PowerSeries.coeff_smul, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    E₄_coeff_zero, E₆_coeff_zero, E₄_qExpansion_coeff_one, E₆_qExpansion_coeff_one,
    E12_qExpansion_coeff_one, E12_coeff_zero,
    -PowerSeries.coeff_zero_eq_constantCoeff]

/-- **Ramanujan's weight-12 identity**: `691 • E₁₂ = 441 • E₄³ + 250 • E₆²` in
`M₁₂(SL(2, ℤ))`, proved via the Sturm bound: the difference `combo` has
q-expansion coefficients `0` and `1` equal to zero, and the Sturm bound at
weight 12 is `12 / 12 = 1`. -/
theorem E12_rel : (691 : ℂ) • E₁₂
    = (441 : ℂ) • ModularForm.mcast (by decide) (E₄.pow 3)
      + (250 : ℂ) • ModularForm.mcast (by decide) (E₆.pow 2) := by
  have h2 : (2 : ℕ∞) ≤ (qExpansion 1 combo).order :=
    PowerSeries.nat_le_order _ 2 (by
      intro i hi
      match i with
      | 0 => exact combo_coeff_zero
      | 1 => exact combo_coeff_one)
  have hsturm : (1 : ℕ∞) < (qExpansion 1 combo).order :=
    lt_of_lt_of_le (by norm_num) h2
  have h0 := ModularForm.sturm_bound_levelOne_nat (k := 12) hsturm
  apply eq_of_sub_eq_zero
  simpa only [combo, sub_sub] using h0

end RamanujanWeight12

end

section

/- Coefficient identities for the Eisenstein series in weights four, six and twelve. -/

open UpperHalfPlane ModularForm EisensteinSeries ArithmeticFunction Polynomial
open scoped MatrixGroups

namespace RamanujanCongruence

/- ### Basic coefficient lemmas -/

lemma coeff_add' {P Q : PowerSeries ℂ} (n : ℕ) :
    (P + Q).coeff n = P.coeff n + Q.coeff n := rfl

lemma coeff_sub' {P Q : PowerSeries ℂ} (n : ℕ) :
    (P - Q).coeff n = P.coeff n - Q.coeff n := rfl

/-- The q-expansion coefficients of `E₄` are the integers `240 σ₃(n)`. -/
theorem E4_coeff_eq (m : ℕ) :
    (qExpansion 1 (E₄ : ModularForm 𝒮ℒ 4)).coeff m
      = ((if m = 0 then 1 else 240 * (sigma 3 m : ℤ) : ℤ) : ℂ) := by
  have hk4 : 3 ≤ (4 : ℕ) := by norm_num
  have hk4e : Even (4 : ℕ) := by decide
  have h := E_qExpansion_coeff (k := 4) hk4 hk4e m
  rw [h, RamanujanWeight12.bernoulli_four]
  split_ifs with hm <;> push_cast <;> norm_num

/-- The q-expansion coefficients of `E₆` are the integers `−504 σ₅(n)`. -/
theorem E6_coeff_eq (m : ℕ) :
    (qExpansion 1 (E₆ : ModularForm 𝒮ℒ 6)).coeff m
      = ((if m = 0 then 1 else -504 * (sigma 5 m : ℤ) : ℤ) : ℂ) := by
  have hk6 : 3 ≤ (6 : ℕ) := by norm_num
  have hk6e : Even (6 : ℕ) := by decide
  have h := E_qExpansion_coeff (k := 6) hk6 hk6e m
  rw [h, RamanujanWeight12.bernoulli_six]
  split_ifs with hm <;> push_cast <;> norm_num

/- ### The two coefficient identities -/

/-- **Jacobi's identity, coefficient form**: as power series,
`(qExpansion E₄)³ − (qExpansion E₆)² = 1728 • qExpansion Δ`. -/
theorem E4cube_sub_E6sq_qExpansion :
    (qExpansion 1 (E₄ : ModularForm 𝒮ℒ 4)) ^ 3 - (qExpansion 1 (E₆ : ModularForm 𝒮ℒ 6)) ^ 2
      = (1728 : ℂ) • qExpansion 1 (ModularForm.discriminant : ℍ → ℂ) := by
  -- the q-expansion of the combination `E₄³ − E₆²` (weight 12)
  have hqJ : qExpansion 1 ((ModularForm.mcast (show (3 : ℤ) * 4 = 12 by decide) (E₄.pow 3)
      - ModularForm.mcast (show (2 : ℤ) * 6 = 12 by decide) (E₆.pow 2) : ModularForm 𝒮ℒ 12))
      = (qExpansion 1 (E₄ : ModularForm 𝒮ℒ 4)) ^ 3
        - (qExpansion 1 (E₆ : ModularForm 𝒮ℒ 6)) ^ 2 := by
    have hsub : qExpansion 1 ((ModularForm.mcast (show (3 : ℤ) * 4 = 12 by decide) (E₄.pow 3)
        - ModularForm.mcast (show (2 : ℤ) * 6 = 12 by decide) (E₆.pow 2) : ModularForm 𝒮ℒ 12))
        = qExpansion 1 (ModularForm.mcast (show (3 : ℤ) * 4 = 12 by decide) (E₄.pow 3))
          - qExpansion 1 (ModularForm.mcast (show (2 : ℤ) * 6 = 12 by decide) (E₆.pow 2)) := by
      have h := (ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL 12).map_sub
        (ModularForm.mcast (show (3 : ℤ) * 4 = 12 by decide) (E₄.pow 3))
        (ModularForm.mcast (show (2 : ℤ) * 6 = 12 by decide) (E₆.pow 2))
      exact h
    rw [hsub, ModularForm.qExpansion_mcast (by decide) rfl,
      ModularForm.qExpansion_mcast (by decide) rfl,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  -- pointwise, the combination equals 1728 • Δ
  have hpt : ∀ z : ℍ, ((ModularForm.mcast (show (3 : ℤ) * 4 = 12 by decide) (E₄.pow 3)
      - ModularForm.mcast (show (2 : ℤ) * 6 = 12 by decide) (E₆.pow 2) :
        ModularForm 𝒮ℒ 12) : ℍ → ℂ) z
      = (1728 : ℂ) * (ModularForm.discriminant : ℍ → ℂ) z := by
    intro z
    have hcoe4 : ((ModularForm.mcast (show (3 : ℤ) * 4 = 12 by decide) (E₄.pow 3) :
        ModularForm 𝒮ℒ 12) : ℍ → ℂ) = fun w ↦ E₄ w ^ 3 := by
      rw [coe_mcast, ModularForm.coe_pow]
      funext w
      rfl
    have hcoe6 : ((ModularForm.mcast (show (2 : ℤ) * 6 = 12 by decide) (E₆.pow 2) :
        ModularForm 𝒮ℒ 12) : ℍ → ℂ) = fun w ↦ E₆ w ^ 2 := by
      rw [coe_mcast, ModularForm.coe_pow]
      funext w
      rfl
    have hval : ((ModularForm.mcast (show (3 : ℤ) * 4 = 12 by decide) (E₄.pow 3)
        - ModularForm.mcast (show (2 : ℤ) * 6 = 12 by decide) (E₆.pow 2) :
          ModularForm 𝒮ℒ 12) : ℍ → ℂ) z
        = E₄ z ^ 3 - E₆ z ^ 2 := by
      rw [FunLike.coe_sub, Pi.sub_apply, hcoe4, hcoe6]
    rw [hval, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z]
    field_simp
  -- transport through the function `z ↦ 1728 • Δ z`
  have hfun : ((ModularForm.mcast (show (3 : ℤ) * 4 = 12 by decide) (E₄.pow 3)
      - ModularForm.mcast (show (2 : ℤ) * 6 = 12 by decide) (E₆.pow 2) : ModularForm 𝒮ℒ 12) : ℍ → ℂ)
      = fun z ↦ (1728 : ℂ) * (ModularForm.discriminant : ℍ → ℂ) z :=
    funext hpt
  have hcoe : (((1728 : ℂ) • (CuspForm.discriminant : CuspForm 𝒮ℒ 12) :
      CuspForm 𝒮ℒ 12) : ℍ → ℂ)
      = fun z ↦ (1728 : ℂ) * (ModularForm.discriminant : ℍ → ℂ) z := by
    funext z
    rw [FunLike.coe_smul, Pi.smul_apply]
    rfl
  have hsmul : qExpansion 1 (((1728 : ℂ) • (CuspForm.discriminant : CuspForm 𝒮ℒ 12) :
      CuspForm 𝒮ℒ 12) : ℍ → ℂ)
      = (1728 : ℂ) • qExpansion 1 (ModularForm.discriminant : ℍ → ℂ) := by
    have h := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (1728 : ℂ)
      (CuspForm.discriminant : CuspForm 𝒮ℒ 12)
    exact h
  calc (qExpansion 1 (E₄ : ModularForm 𝒮ℒ 4)) ^ 3
      - (qExpansion 1 (E₆ : ModularForm 𝒮ℒ 6)) ^ 2
      = qExpansion 1 ((ModularForm.mcast (show (3 : ℤ) * 4 = 12 by decide) (E₄.pow 3)
          - ModularForm.mcast (show (2 : ℤ) * 6 = 12 by decide) (E₆.pow 2) :
            ModularForm 𝒮ℒ 12)) := hqJ.symm
    _ = qExpansion 1 (((1728 : ℂ) • (CuspForm.discriminant : CuspForm 𝒮ℒ 12) :
          CuspForm 𝒮ℒ 12) : ℍ → ℂ) :=
          congrArg (qExpansion (1 : ℝ)) (hfun.trans hcoe.symm)
    _ = (1728 : ℂ) • qExpansion 1 (ModularForm.discriminant : ℍ → ℂ) := hsmul

/-- **Ramanujan's identity, coefficient form**: as power series,
`691 • qExpansion E₁₂ = 441 • (qExpansion E₄)³ + 250 • (qExpansion E₆)²`. -/
theorem E12_rel_qExpansion :
    (691 : ℂ) • qExpansion 1 RamanujanWeight12.E₁₂
      = (441 : ℂ) • (qExpansion 1 (E₄ : ModularForm 𝒮ℒ 4)) ^ 3
        + (250 : ℂ) • (qExpansion 1 (E₆ : ModularForm 𝒮ℒ 6)) ^ 2 := by
  have hcombo : RamanujanWeight12.combo = 0 := by
    unfold RamanujanWeight12.combo
    rw [RamanujanWeight12.E12_rel]
    module
  have hq0 : qExpansion 1 RamanujanWeight12.combo = 0 := by
    rw [hcombo]
    exact (ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL 12).map_zero
  rw [RamanujanWeight12.combo_qExpansion_eq] at hq0
  rw [pow_three, pow_two, ← mul_assoc (qExpansion 1 (E₄ : ModularForm 𝒮ℒ 4))
    (qExpansion 1 (E₄ : ModularForm 𝒮ℒ 4)) (qExpansion 1 (E₄ : ModularForm 𝒮ℒ 4)),
    ← sub_eq_zero]
  have hrrw : ∀ x y z : PowerSeries ℂ, x - (y + z) = x - y - z := fun _ _ _ ↦ by module
  rw [hrrw]
  exact hq0

end RamanujanCongruence

end

namespace LehmerSteps

open ArithmeticFunction

lemma sigma_prime {p : ℕ} (hp : p.Prime) (k : ℕ) : sigma k p = 1 + p ^ k := by
  simpa [Finset.sum_range_succ] using sigma_apply_prime_pow (k := k) (i := 1) hp

end LehmerSteps

section

/- A necessary congruence modulo 32 for a prime with vanishing Ramanujan coefficient.
It follows from E₄² = E₈ and the weight-twelve Eisenstein identity. -/

namespace LehmerSieve

open UpperHalfPlane ModularForm EisensteinSeries ArithmeticFunction PowerSeries
open scoped MatrixGroups
open RamanujanWeight12 RamanujanCongruence RamanujanTau

noncomputable abbrev Q4 := qExpansion 1 E₄
noncomputable abbrev E8 : ModularForm 𝒮ℒ 8 := E (k := 8) (by decide)
noncomputable abbrev Q8 := qExpansion 1 E8

lemma coeff_E8 (n : ℕ) (hn : n ≠ 0) : Q8.coeff n = 480 * (sigma 7 n : ℂ) := by
  have hb : bernoulli 8 = -(1 / 30 : ℚ) := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_eight]
  rw [Q8, E8, E_qExpansion_coeff _ ⟨4, rfl⟩, if_neg hn, hb]
  push_cast
  ring

lemma E4_square : Q4 ^ 2 = Q8 := by
  let F : ModularForm 𝒮ℒ 8 := ModularForm.mcast (by decide) (E₄.pow 2)
  have hF : qExpansion 1 F = Q4 ^ 2 := by
    rw [show F = ModularForm.mcast (by decide) (E₄.pow 2) from rfl,
      ModularForm.qExpansion_mcast (by decide) rfl,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hsub : qExpansion 1 (F - E8 : ModularForm 𝒮ℒ 8) = Q4 ^ 2 - Q8 := by
    rw [← hF]
    exact (ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL 8).map_sub F E8
  have h0 : (qExpansion 1 (F - E8 : ModularForm 𝒮ℒ 8)).coeff 0 = 0 := by
    rw [hsub, coeff_sub', coeff_zero_eq_constantCoeff]
    simp only [map_pow, ← coeff_zero_eq_constantCoeff]
    rw [show Q4.coeff 0 = 1 from E₄_coeff_zero,
      show Q8.coeff 0 = 1 from E_qExpansion_coeff_zero _ ⟨4, rfl⟩]
    norm_num
  have horder : (1 : ℕ∞) ≤ (qExpansion 1 (F - E8 : ModularForm 𝒮ℒ 8)).order :=
    PowerSeries.nat_le_order _ 1 (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact h0)
  have hzero := ModularForm.sturm_bound_levelOne_nat (k := 8) (f := F - E8)
    (lt_of_lt_of_le (by decide : ((8/12 : ℕ) : ℕ∞) < 1) horder)
  rw [hzero] at hsub
  exact sub_eq_zero.mp (hsub.symm.trans (ModularForm.qExpansionAddHom
    one_pos one_mem_strictPeriods_SL 8).map_zero)

noncomputable def A3 : PowerSeries ℤ := PowerSeries.mk fun n => (sigma 3 n : ℤ)

lemma E4_series : Q4 - 1 = C (240 : ℂ) * PowerSeries.map (Int.castRingHom ℂ) A3 := by
  ext n
  rw [coeff_sub', PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
  change (qExpansion 1 E₄).coeff n - _ = _
  rw [E4_coeff_eq]
  simp only [A3, coeff_mk, Int.coe_castRingHom, Int.cast_natCast]
  split_ifs with h <;> simp [*]

lemma weight12_coeff (n : ℕ) (hn : n ≠ 0) :
    691 * (Q4 ^ 3).coeff n = 65520 * (sigma 11 n : ℂ) + 432000 * (τ n : ℂ) := by
  have hE := congrArg (fun P : PowerSeries ℂ => P.coeff n) E12_rel_qExpansion
  have hD := congrArg (fun P : PowerSeries ℂ => P.coeff n) E4cube_sub_E6sq_qExpansion
  simp only [coeff_add', coeff_sub', PowerSeries.coeff_smul, smul_eq_mul,
    E12_qExpansion_coeff hn, LehmerBridge.qExpansion_coeff] at hE hD
  change 691 * ((qExpansion 1 E₄)^3).coeff n = _
  linear_combination -hE + 250 * hD

/-- Exact remainder from the cube of the nonconstant part of the weight-four series. -/
lemma divisor_identity (n : ℕ) (hn : n ≠ 0) :
    600 * τ n = 1382 * (sigma 7 n : ℤ) - 691 * (sigma 3 n : ℤ)
      - 91 * (sigma 11 n : ℤ) + 19200 * 691 * (A3^3).coeff n := by
  have hcube : Q4 ^ 3 = C (13824000 : ℂ) * PowerSeries.map (Int.castRingHom ℂ) (A3^3)
      + C (3 : ℂ) * Q8 - C (3 : ℂ) * Q4 + 1 := by
    calc Q4 ^ 3 = (Q4 - 1)^3 + C (3 : ℂ) * Q4^2 - C (3 : ℂ) * Q4 + 1 := by
          norm_num only [map_ofNat]
          ring
      _ = _ := by
        rw [E4_series, E4_square, mul_pow, ← map_pow, ← map_pow]
        norm_num
  have h := weight12_coeff n hn
  rw [hcube, coeff_add', coeff_sub', coeff_add', coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_map, coeff_one, if_neg hn, coeff_E8 n hn, show Q4.coeff n =
      240 * (sigma 3 n : ℂ) by simpa [hn] using E4_coeff_eq n] at h
  exact_mod_cast (show 600 * (τ n : ℂ) = 1382 * (sigma 7 n : ℂ) - 691 * (sigma 3 n : ℂ)
    - 91 * (sigma 11 n : ℂ) + 19200 * 691 * ((A3 ^ 3).coeff n : ℂ) by
      linear_combination -h / 720)

/-- In characteristic three the cube contains only powers of X with exponent divisible by three. -/
lemma cube_coeff_dvd_three {n : ℕ} (hn : ¬ 3 ∣ n) : (3 : ℤ) ∣ (A3^3).coeff n := by
  let f := PowerSeries.map (Int.castRingHom (ZMod 3)) A3
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hf := MvPowerSeries.map_frobenius_expand (f := f) 3 (by decide)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at hf
  have hpow : f^3 = expand 3 (by decide) f := hf.symm
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change (Int.castRingHom (ZMod 3)) ((A3^3).coeff n) = 0
  rw [← coeff_map, map_pow]
  change (f^3).coeff n = 0
  rw [hpow, coeff_expand_of_not_dvd _ _ _ hn]

end LehmerSieve

end

/- The logarithmic derivative of the defining product for Ramanujan's tau function. -/

namespace LehmerEuler

open PowerSeries PowerSeries.WithPiTopology Filter Topology ArithmeticFunction

noncomputable def theta {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  X * derivative R f

theorem coeff_theta {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    (theta f).coeff n = n * f.coeff n := by
  cases n with
  | zero => simp [theta]
  | succ n =>
    rw [theta, ← pow_one (X : PowerSeries R), coeff_X_pow_mul, coeff_derivative]
    push_cast
    ring

theorem theta_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    theta (f * g) = theta f * g + f * theta g := by
  simp only [theta, Derivation.leibniz, smul_eq_mul]
  ring

theorem theta_pow {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    theta (f ^ n) = n * f ^ (n - 1) * theta f := by
  simp only [theta, derivative_pow]
  ring

theorem map_theta {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (f : PowerSeries R) :
    PowerSeries.map g (theta f) = theta (PowerSeries.map g f) := by
  ext n
  simp [coeff_map, coeff_theta]

/-- The coefficient at a positive multiple of d is d. -/
noncomputable def lambert (d : ℕ) : PowerSeries ℤ :=
  mk fun n => if d ∣ n ∧ n ≠ 0 then (d : ℤ) else 0

lemma lambert_factor {d : ℕ} (hd : 0 < d) :
    (1 - X ^ d) * lambert d = (C (d : ℤ)) * X ^ d := by
  ext n
  rw [sub_mul, one_mul, coeff_C_mul, coeff_X_pow, map_sub, coeff_X_pow_mul']
  simp only [lambert, coeff_mk]
  by_cases h : d ≤ n
  · rw [if_pos h]
    have hdvd : d ∣ n - d ↔ d ∣ n := Nat.dvd_sub_iff_left h dvd_rfl
    by_cases he : n = d
    · subst n
      simp [hd.ne']
    · have hn : n ≠ 0 := by omega
      have hn' : n-d ≠ 0 := by omega
      simp [hdvd, hn, hn', he]
  · have hn : n ≠ d := by omega
    have hno : ¬ (d ∣ n ∧ n ≠ 0) := fun ⟨hdiv, hn0⟩ => h (Nat.le_of_dvd (by omega) hdiv)
    simp [h, hn, hno]

lemma theta_factor {d : ℕ} (hd : 0 < d) :
    theta ((1 - X ^ d : PowerSeries ℤ) ^ 24) =
    -24 * lambert d * (1 - X ^ d) ^ 24 := by
  have h : theta (1 - X ^ d : PowerSeries ℤ) = -((1 - X ^ d) * lambert d) := by
    rw [lambert_factor hd]
    ext n
    rw [coeff_theta, map_sub, coeff_one, coeff_X_pow, map_neg, coeff_C_mul, coeff_X_pow]
    split_ifs <;> simp_all
  rw [theta_pow, h, show (24 - 1 : ℕ) = 23 from rfl]
  push_cast
  ring

noncomputable def partialDelta (N : ℕ) : PowerSeries ℤ :=
  X * ∏ i ∈ Finset.range N, (1 - X ^ (i+1)) ^ 24

lemma partial_theta (N : ℕ) : theta (partialDelta N) =
    (1 - 24 * ∑ i ∈ Finset.range N, lambert (i+1)) * partialDelta N := by
  induction N with
  | zero => simp [partialDelta, theta]
  | succ N ih =>
    have hs : partialDelta (N+1) = partialDelta N * (1 - X ^ (N+1)) ^ 24 := by
      simp only [partialDelta, Finset.prod_range_succ, mul_assoc]
    rw [hs, theta_mul, ih, theta_factor (Nat.succ_pos _), Finset.sum_range_succ]
    generalize (1 - X ^ (N+1) : PowerSeries ℤ) ^ 24 = F
    ring

noncomputable def divisorSeries (k : ℕ) : PowerSeries ℤ :=
  mk fun n => (sigma k n : ℤ)

lemma lambert_tendsto : Tendsto (fun N => ∑ i ∈ Finset.range N, lambert (i+1)) atTop
    (𝓝 (divisorSeries 1)) := by
  rw [tendsto_iff_coeff_tendsto]
  intro n
  apply tendsto_atTop_of_eventually_const (i₀ := n)
  intro N hN
  simp only [map_sum, lambert, coeff_mk, divisorSeries]
  by_cases hn : n = 0
  · simp [hn]
  simp only [hn, ne_eq, not_false_eq_true, and_true]
  have hs : ∑ i ∈ Finset.range N, (if i+1 ∣ n then ((i+1 : ℕ) : ℤ) else 0) =
      ∑ i ∈ Finset.range (N+1), (if i ∣ n then (i : ℤ) else 0) := by
    rw [Finset.sum_range_succ']
    simp
  rw [hs, ← Finset.sum_filter, ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  have he : (Finset.range (N+1)).filter (· ∣ n) = n.divisors := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors, hn, ne_eq,
      not_false_eq_true, and_true]
    exact ⟨And.right, fun hd => ⟨by have := Nat.le_of_dvd (by omega : 0 < n) hd; omega, hd⟩⟩
  rw [he]

theorem theta_delta : theta RamanujanTau.Δ = (1 - 24 * divisorSeries 1) * RamanujanTau.Δ := by
  have h := (hasProd_pnat_iff_hasProd_succ
    (f := fun j : ℕ => (1 - X ^ j : PowerSeries ℤ) ^ 24)).mp RamanujanTau.multipliable.hasProd
  have hD : Tendsto partialDelta atTop (𝓝 RamanujanTau.Δ) :=
    (tendsto_const_nhds (x := (X : PowerSeries ℤ))).mul h.tendsto_prod_nat
  have htheta : Tendsto (fun N => theta (partialDelta N)) atTop (𝓝 (theta RamanujanTau.Δ)) := by
    rw [tendsto_iff_coeff_tendsto]
    intro n
    simp only [coeff_theta]
    exact tendsto_const_nhds.mul (((continuous_coeff ℤ n).tendsto _).comp hD)
  simp only [partial_theta] at htheta
  exact tendsto_nhds_unique htheta
    ((tendsto_const_nhds.sub (tendsto_const_nhds.mul lambert_tendsto)).mul hD)

end LehmerEuler

/- Two identities between Eisenstein series, expressed over the integers. -/

namespace LehmerEisenstein

open PowerSeries ArithmeticFunction LehmerEuler
open UpperHalfPlane EisensteinSeries ModularForm
open scoped MatrixGroups

noncomputable def series (k : ℕ) (a : ℤ) : PowerSeries ℤ :=
  1 + C a * divisorSeries k

lemma coeff_series (k : ℕ) (a : ℤ) (n : ℕ) :
    (series k a).coeff n = if n = 0 then 1 else a * (sigma k n : ℤ) := by
  simp only [series, map_add, coeff_one, coeff_C_mul, divisorSeries, coeff_mk]
  split_ifs with h <;> simp [*]

lemma map_four : PowerSeries.map (Int.castRingHom ℂ) (series 3 240) = qExpansion 1 E₄ := by
  ext n
  rw [coeff_map, coeff_series, RamanujanCongruence.E4_coeff_eq]
  rfl

lemma map_six : PowerSeries.map (Int.castRingHom ℂ) (series 5 (-504)) = qExpansion 1 E₆ := by
  ext n
  rw [coeff_map, coeff_series, RamanujanCongruence.E6_coeff_eq]
  rfl

lemma map_eight : PowerSeries.map (Int.castRingHom ℂ) (series 7 480) = LehmerSieve.Q8 := by
  ext n
  rw [coeff_map, coeff_series]
  by_cases hn : n = 0
  · subst n
    simp only [↓reduceIte, map_one]
    exact (E_qExpansion_coeff_zero _ ⟨4, rfl⟩).symm
  · rw [if_neg hn, LehmerSieve.coeff_E8 n hn]
    simp

lemma map_delta : PowerSeries.map (Int.castRingHom ℂ) RamanujanTau.Δ =
    qExpansion 1 ModularForm.discriminant := by
  ext n
  rw [coeff_map, LehmerBridge.qExpansion_coeff]
  rfl

theorem jacobi : series 3 240 ^ 3 - series 5 (-504) ^ 2 = C (1728 : ℤ) * RamanujanTau.Δ := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [map_sub, map_mul, map_pow, map_pow, map_four, map_six, PowerSeries.map_C, map_delta,
    RamanujanCongruence.E4cube_sub_E6sq_qExpansion, smul_eq_C_mul]
  norm_num

theorem four_squared : series 3 240 ^ 2 = series 7 480 := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [map_pow, map_four, map_eight]
  exact LehmerSieve.E4_square

end LehmerEisenstein

/- Ramanujan's congruences modulo five and seven for the product definition of tau. -/

namespace LehmerCongruences

open PowerSeries ArithmeticFunction RamanujanTau LehmerEuler LehmerEisenstein

noncomputable abbrev reduceAt (p : ℕ) := PowerSeries.map (Int.castRingHom (ZMod p))

noncomputable abbrev eis (p k : ℕ) (a : ℤ) := reduceAt p (series k a)

lemma coeff_eis (p k : ℕ) (a : ℤ) (n : ℕ) : (eis p k a).coeff n =
    if n = 0 then 1 else (a : ZMod p) * (sigma k n : ZMod p) := by
  rw [eis, reduceAt, coeff_map, coeff_series]
  split_ifs <;> simp

lemma eis_ne_zero (p k : ℕ) [Fact p.Prime] (a : ℤ) : eis p k a ≠ 0 := by
  intro h
  have hc := congrArg (coeff 0) h
  rw [coeff_eis, if_pos rfl] at hc
  exact one_ne_zero (hc.trans (by simp))

lemma sigma_fermat (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (sigma p n : ZMod p) = (sigma 1 n : ZMod p) := by
  simp [sigma_apply, ZMod.pow_card]

lemma eis_trivial (p k : ℕ) (a : ℤ) (ha : (a : ZMod p) = 0) : eis p k a = 1 := by
  ext n
  rw [coeff_eis, coeff_one, ha, zero_mul]

lemma eis_fermat (p : ℕ) [Fact p.Prime] (a : ℤ) (ha : (a : ZMod p) = -24) :
    eis p p a = eis p 1 (-24) := by
  ext n
  simp only [coeff_eis, ha, Int.cast_neg, Int.cast_ofNat, sigma_fermat]

lemma theta_delta_mod (p : ℕ) :
    theta (reduceAt p Δ) = eis p 1 (-24) * reduceAt p Δ := by
  have h : theta Δ = series 1 (-24) * Δ := by
    rw [theta_delta, series]
    simp only [map_neg, map_ofNat]
    ring
  exact (map_theta _ _).symm.trans ((congrArg (reduceAt p) h).trans (map_mul _ _ _))

lemma jacobi_mod (p : ℕ) :
    eis p 3 240 ^ 3 - eis p 5 (-504) ^ 2 = C (1728 : ZMod p) * reduceAt p Δ := by
  simpa only [map_sub, map_pow, map_mul, reduceAt, map_C, Int.coe_castRingHom, Int.cast_ofNat]
    using congrArg (reduceAt p) jacobi

lemma theta_sub {R : Type*} [CommRing R] (A B : PowerSeries R) :
    theta (A-B) = theta A - theta B := by simp [theta, mul_sub]

lemma theta_C_mul {R : Type*} [CommRing R] (c : R) (A : PowerSeries R) :
    theta (C c * A) = C c * theta A := by simp [theta]; ring

/-- Reducing the discriminant identity modulo five and differentiating it cancels the
weight-six series, whose constant coefficient is one. -/
theorem tau_mod_five (n : ℕ) : (τ n : ZMod 5) = n * (sigma 1 n : ZMod 5) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let B := eis 5 5 (-504)
  let F := reduceAt 5 Δ
  have hj := jacobi_mod 5
  rw [eis_trivial 5 3 240 (by decide), one_pow] at hj
  have h := congrArg theta hj
  have hF : theta F = B * F := by
    rw [theta_delta_mod, ← eis_fermat 5 (-504) (by decide)]
  change theta (1 - B ^ 2) = theta (C (1728 : ZMod 5) * F) at h
  rw [theta_sub, theta_pow, theta_C_mul, hF] at h
  have hc : B * (C (-2 : ZMod 5) * theta B) = B * (C (1728 : ZMod 5) * F) := by
    simp only [show theta (1 : PowerSeries (ZMod 5)) = 0 by simp [theta],
      zero_sub, Nat.reduceSub, pow_one, Nat.cast_ofNat] at h
    simp only [map_neg, map_ofNat] at h ⊢
    linear_combination h
  have eqn := congrArg (coeff n) (mul_left_cancel₀ (eis_ne_zero 5 5 (-504)) hc)
  by_cases hn : n = 0
  · simp [hn, τ_zero]
  rw [coeff_C_mul, coeff_C_mul, coeff_theta, coeff_eis, if_neg hn, sigma_fermat] at eqn
  change (-2 : ZMod 5) * (n * ((-504 : ℤ) * (sigma 1 n : ZMod 5))) = 1728 * (τ n : ZMod 5) at eqn
  exact (show ∀ x y z : ZMod 5, -2 * (x * ((-504 : ℤ) * y)) = 1728 * z → z = x*y
    from by decide +kernel) _ _ _ eqn

/-- Modulo seven the square of the weight-four series agrees with the weight-two series.
It cancels after differentiating the discriminant identity. -/
theorem tau_mod_seven (n : ℕ) : (τ n : ZMod 7) = n * (sigma 3 n : ZMod 7) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let A := eis 7 3 240
  let F := reduceAt 7 Δ
  have hs : A ^ 2 = eis 7 1 (-24) := by
    have he : A ^ 2 = eis 7 7 480 := by simpa only [map_pow] using congrArg (reduceAt 7) four_squared
    exact he.trans (eis_fermat 7 480 (by decide))
  have hj := jacobi_mod 7
  rw [eis_trivial 7 5 (-504) (by decide), one_pow] at hj
  have h := congrArg theta hj
  have hF : theta F = A ^ 2 * F := by rw [theta_delta_mod, ← hs]
  change theta (A ^ 3 - 1) = theta (C (1728 : ZMod 7) * F) at h
  rw [theta_sub, theta_pow, theta_C_mul, hF] at h
  have hc : A ^ 2 * (C (3 : ZMod 7) * theta A) = A ^ 2 * (C (1728 : ZMod 7) * F) := by
    simp only [show theta (1 : PowerSeries (ZMod 7)) = 0 by simp [theta],
      sub_zero, Nat.reduceSub, Nat.cast_ofNat] at h
    simp only [map_ofNat] at h ⊢
    linear_combination h
  have eqn := congrArg (coeff n) (mul_left_cancel₀ (pow_ne_zero 2 (eis_ne_zero 7 3 240)) hc)
  by_cases hn : n = 0
  · simp [hn, τ_zero]
  rw [coeff_C_mul, coeff_C_mul, coeff_theta, coeff_eis, if_neg hn] at eqn
  change (3 : ZMod 7) * (n * ((240 : ℤ) * (sigma 3 n : ZMod 7))) = 1728 * (τ n : ZMod 7) at eqn
  exact (show ∀ x y z : ZMod 7, 3 * (x * ((240 : ℤ) * y)) = 1728 * z → z = x*y
    from by decide +kernel) _ _ _ eqn

end LehmerCongruences

/- A parity refinement of the weight-twelve Eisenstein congruence.
For indices equal to seven modulo eight, the cubic remainder is even. -/

namespace LehmerParity

open ArithmeticFunction PowerSeries RamanujanTau LehmerSieve

private abbrev supported (x : ZMod 8) : Prop := x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4

private lemma support_mul (a b : ZMod 8) : supported a → supported b → supported (a*b) := by
  revert a b
  decide +kernel

private lemma sigma_support (n : ℕ) : (sigma 3 n : ZMod 2) ≠ 0 → supported n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    intro h
    rcases hp.eq_two_or_odd with rfl | hodd
    · push_cast
      clear h
      induction k with
      | zero => exact Or.inr (Or.inl (by simp))
      | succ k ih =>
        rw [pow_succ]
        exact support_mul _ _ ih (by decide)
    · have hp2 : (p : ZMod 2) = 1 := by rw [← ZMod.natCast_mod p 2, hodd]; rfl
      rw [sigma_apply_prime_pow hp] at h
      push_cast at h
      simp [hp2] at h
      have heven : Even k := by
        by_contra hne
        have he : 2 ∣ k+1 := by simpa [Nat.even_iff, Nat.dvd_iff_mod_eq_zero] using
            (show (k+1)%2=0 from by rw [Nat.even_iff] at hne; omega)
        exact h (by exact_mod_cast (ZMod.natCast_eq_zero_iff (k+1) 2).mpr he)
      obtain ⟨t, ht⟩ := heven
      have hs : (p : ZMod 8)^2 = 1 := by
        have ht8 : ∀ x : ZMod 8, x.val % 2 = 1 → x ^ 2 = 1 := by decide
        apply ht8
        simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using hodd
      rw [Nat.cast_pow, show k = 2*t by omega, pow_mul, hs, one_pow]
      exact Or.inr (Or.inl rfl)
  | coprime a b _ _ hab ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.cast_mul, Nat.cast_mul]
    intro hn
    exact support_mul _ _ (ia (left_ne_zero_of_mul hn)) (ib (right_ne_zero_of_mul hn))

/-- No nonzero term of the cubic convolution in characteristic two can
have index seven modulo eight. -/
theorem even_cube {n : ℕ} (hn : n % 8 = 7) : (2 : ℤ) ∣ (A3 ^ 3).coeff n := by
  let f := PowerSeries.map (Int.castRingHom (ZMod 2)) A3
  have hf (j : ℕ) : f.coeff j = (sigma 3 j : ZMod 2) := by simp [f, A3]
  have hfrob := MvPowerSeries.map_frobenius_expand (f := f) 2 (by decide)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at hfrob
  have hsq : f^2 = expand 2 (by decide) f := hfrob.symm
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change (Int.castRingHom (ZMod 2)) ((A3^3).coeff n) = 0
  rw [← coeff_map, map_pow]
  change (f^3).coeff n = 0
  rw [pow_succ, hsq, coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨a,b⟩ hab
  have he : a+b=n := by simpa using hab
  rw [coeff_expand]
  split_ifs with ha
  · obtain ⟨j, rfl⟩ := ha
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), hf, hf]
    by_contra h
    have hx := sigma_support _ (left_ne_zero_of_mul h)
    have hy := sigma_support _ (right_ne_zero_of_mul h)
    have hn8 : (n : ZMod 8) = 7 := by rw [← ZMod.natCast_mod n 8, hn]; rfl
    have hsum : (2:ZMod 8)*j + b = 7 := by exact_mod_cast he.symm ▸ hn8
    exact (show ∀ x y : ZMod 8, supported x → supported y → 2*x+y ≠ 7 by decide +kernel)
      _ _ hx hy hsum
  · exact zero_mul _

/-- The prime coefficient agrees with the weight-twelve divisor sum modulo 64
on the progression seven modulo eight. -/
theorem tau_mod64 {p : ℕ} (hp : p.Prime) (hr : p % 8 = 7) :
    (τ p : ZMod 64) = 1 + (p : ZMod 64)^11 := by
  have h := divisor_identity p hp.ne_zero
  obtain ⟨z, hz⟩ := even_cube hr
  rw [hz, LehmerSteps.sigma_prime hp, LehmerSteps.sigma_prime hp,
    LehmerSteps.sigma_prime hp] at h
  push_cast at h
  have ht : ∀ x : ZMod 512, x.val % 8 = 7 →
      1382*x^7 - 691*x^3 - 691*x^11 = 0 := by decide +kernel
  have ht' := ht p (by rw [ZMod.val_natCast]; omega)
  have hd : (512 : ℤ) ∣ 1382*(p:ℤ)^7 - 691*(p:ℤ)^3 - 691*(p:ℤ)^11 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast ht')
  obtain ⟨c, hc⟩ := hd
  let d := τ p - (1 + (p:ℤ)^11)
  have he : 600*d = 512*(c + 75*691*z) := by dsimp [d]; linarith only [h, hc]
  have h64 : (64 : ℤ) ∣ d :=
    ⟨35*(c + 75*691*z) - 41*d, by linarith only [he]⟩
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd d 64).mpr h64
  dsimp only [d] at hcast
  push_cast at hcast
  exact sub_eq_zero.mp hcast

/-- A prime zero on this progression must be minus one modulo 64. -/
theorem residue64_of_zero {p : ℕ} (hp : p.Prime) (hr : p % 8 = 7) (hz : τ p = 0) :
    p % 64 = 63 := by
  have h := tau_mod64 hp hr
  rw [hz, Int.cast_zero] at h
  exact (show ∀ x : ZMod 64, 0 = 1+x^11 → x.val = 63 by decide) p h

end LehmerParity

open RamanujanTau ArithmeticFunction

private lemma residues {p : ℕ} (hp : p.Prime) (hlarge : 7 < p) (hz : τ p = 0) :
    p % 5 = 4 ∧ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) := by
  have h5 := LehmerCongruences.tau_mod_five p
  have h7 := LehmerCongruences.tau_mod_seven p
  rw [hz, LehmerSteps.sigma_prime hp, pow_one] at h5
  rw [hz, LehmerSteps.sigma_prime hp] at h7
  push_cast at h5 h7
  have hu (q : ℕ) (hq : 1 < q) (hlt : q < p) : p % q ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  have t5 : ∀ x : ZMod 5, x.val ≠ 0 → 0 = x*(1+x) → x.val = 4 := by decide
  have t7 : ∀ x : ZMod 7, x.val ≠ 0 → 0 = x*(1+x^3) →
      x.val = 3 ∨ x.val = 5 ∨ x.val = 6 := by decide
  exact ⟨t5 p (by simpa only [ZMod.val_natCast] using hu 5 (by decide) (by omega)) h5,
    t7 p (by simpa only [ZMod.val_natCast] using hu 7 (by decide) hlarge) h7⟩

namespace LehmerNine

open RamanujanTau ArithmeticFunction PowerSeries LehmerSieve LehmerEuler

set_option maxHeartbeats 800000 in
private lemma tau_sigma_three {n : ℕ} (hn : ¬ 3 ∣ n) :
    (τ n : ZMod 3) = (sigma 3 n : ZMod 3) := by
  have h := divisor_identity n (by intro h; simp [h] at hn)
  obtain ⟨c, hc⟩ := cube_coeff_dvd_three hn
  rw [hc] at h
  have table : ∀ x : ZMod 9, 1382*x^7 - 691*x^3 - 91*x^11 = 600*x^3 := by decide
  have hs := Finset.sum_congr (s₁ := n.divisors) rfl (fun (d : ℕ) _ => table d)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  have he : (600 : ZMod 9) * ((τ n : ZMod 9) - (sigma 3 n : ZMod 9)) = 0 := by
    have hh := congrArg (Int.castRingHom (ZMod 9)) h
    simp only [Int.coe_castRingHom] at hh
    push_cast at hh
    simp only [sigma_apply, Nat.cast_sum, Nat.cast_pow] at hh ⊢
    have hz : (19200 * 691 : ZMod 9) * 3 = 0 := by decide
    linear_combination hh + hs + c * hz
  have hd : (9 : ℤ) ∣ 600 * (τ n - sigma 3 n) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact he)
  have cancel (x : ℤ) (hx : (9 : ℤ) ∣ 600*x) : (3 : ℤ) ∣ x := by omega
  apply sub_eq_zero.mp
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (τ n - sigma 3 n) 3).mpr
    (cancel _ hd)

private lemma logarithmic_coeff (n : ℕ) :
    (n - 1 : ℤ) * τ n = -24 * (divisorSeries 1 * Δ).coeff n := by
  have h := congrArg (coeff n) theta_delta
  rw [coeff_theta, sub_mul, one_mul, mul_assoc,
    show (24 : PowerSeries ℤ) = C 24 by simp, map_sub, coeff_C_mul] at h
  change (n : ℤ) * τ n = τ n - 24 * _ at h
  linear_combination h

private lemma sigma_vanish {n : ℕ} (hn : n % 3 = 2) :
    (sigma 3 n : ZMod 3) = 0 := by
  rw [← tau_sigma_three (by omega : ¬ 3 ∣ n)]
  have h := congrArg (Int.castRingHom (ZMod 3)) (logarithmic_coeff n)
  simp only [Int.coe_castRingHom] at h
  push_cast at h
  have h2 : (n : ZMod 3) = 2 := by rw [← ZMod.natCast_mod n 3, hn]; rfl
  simpa [h2, show (24 : ZMod 3) = 0 by decide, show (2 - 1 : ZMod 3) = 1 by decide] using h

private lemma convolution_mod_three {n : ℕ} (hn : n % 3 = 2) :
    (((divisorSeries 1 * Δ).coeff n : ℤ) : ZMod 3) = (((A3 ^ 2).coeff n : ℤ) : ZMod 3) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  simp only [pow_two, coeff_mul, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hab
  have hab' : a+b=n := by simpa using hab
  simp only [divisorSeries, A3, coeff_mk, Int.cast_natCast]
  change (sigma 1 a : ZMod 3) * (τ b : ZMod 3) = (sigma 3 a : ZMod 3) * (sigma 3 b : ZMod 3)
  rw [← LehmerCongruences.sigma_fermat 3 a]
  by_cases hb : 3 ∣ b
  · rw [sigma_vanish (n := a) (by omega), zero_mul, zero_mul]
  · rw [tau_sigma_three hb]

private lemma square_coeff {n : ℕ} (hn : n ≠ 0) :
    120 * (A3^2).coeff n = (sigma 7 n : ℤ) - sigma 3 n := by
  have h : (LehmerEisenstein.series 3 240)^2 = LehmerEisenstein.series 7 480 :=
    LehmerEisenstein.four_squared
  have hs : C (57600 : ℤ) * A3^2 + C (480 : ℤ) * A3 + 1 =
      LehmerEisenstein.series 7 480 := by
    rw [← h]
    change _ = (1 + C (240 : ℤ) * A3)^2
    simp only [map_ofNat]
    ring
  have hc := congrArg (coeff n) hs
  simp only [map_add, coeff_C_mul, coeff_one, if_neg hn, LehmerEisenstein.coeff_series,
    A3, coeff_mk] at hc
  change 57600 * (A3^2).coeff n + 480 * (sigma 3 n : ℤ) + 0 = 480 * (sigma 7 n : ℤ) at hc
  linarith only [hc]

/-- For a prime equal to two modulo three the tau coefficient equals p+1 modulo nine. -/
theorem tau_mod_nine {p : ℕ} (hp : p.Prime) (hr : p % 3 = 2) :
    (τ p : ZMod 9) = (p : ZMod 9) + 1 := by
  have hc := convolution_mod_three hr
  have hd : (3 : ℤ) ∣ (divisorSeries 1 * Δ).coeff p - (A3 ^ 2).coeff p :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact sub_eq_zero.mpr hc)
  obtain ⟨k, hk⟩ := hd
  have hs := square_coeff hp.ne_zero
  rw [LehmerSteps.sigma_prime hp, LehmerSteps.sigma_prime hp] at hs
  push_cast at hs
  have he : 5 * ((p : ℤ)-1) * τ p + (p : ℤ)^7 - (p : ℤ)^3 = -360*k := by
    linear_combination 5 * logarithmic_coeff p - 120 * hk - hs
  have hz := congrArg (Int.castRingHom (ZMod 9)) he
  simp only [Int.coe_castRingHom] at hz
  push_cast at hz
  have tab : ∀ x y : ZMod 9, x.val % 3 = 2 → 5*(x-1)*y+x^7-x^3 = 0 → y = x+1 := by decide
  apply tab p _ (by rw [ZMod.val_natCast]; omega)
  simpa [show (360 : ZMod 9) = 0 by decide] using hz

end LehmerNine

namespace LehmerConvolution

open PowerSeries ArithmeticFunction RamanujanTau LehmerEisenstein LehmerEuler
open UpperHalfPlane ModularForm EisensteinSeries RamanujanWeight12 RamanujanCongruence
open scoped MatrixGroups

def S (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n+1), sigma 5 i * sigma 5 (n-i)

lemma coeff_square (n : ℕ) : ((divisorSeries 5)^2).coeff n = (S n : ℤ) := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [divisorSeries, S]

theorem identity {n : ℕ} (hn : n ≠ 0) : 756 * τ n =
    65 * (sigma 11 n : ℤ) + 691 * (sigma 5 n : ℤ) - 174132 * (S n : ℤ) := by
  have hE := congrArg (fun P : PowerSeries ℂ => P.coeff n) E12_rel_qExpansion
  have hJ := congrArg (fun P : PowerSeries ℂ => P.coeff n) E4cube_sub_E6sq_qExpansion
  simp only [coeff_add', coeff_sub', coeff_smul, smul_eq_mul, E12_qExpansion_coeff hn,
    LehmerBridge.qExpansion_coeff] at hE hJ
  have h6 : 691 * ((qExpansion 1 E₆)^2).coeff n =
      65520 * (sigma 11 n : ℂ) - 762048 * (τ n : ℂ) := by linear_combination -hE - 441*hJ
  have hi : series 5 (-504)^2 = 1 - C (1008 : ℤ) * divisorSeries 5 +
      C (254016 : ℤ) * (divisorSeries 5)^2 := by
    simp only [series, map_neg, map_ofNat]
    ring
  rw [← map_six, ← map_pow, coeff_map, hi, map_add, map_sub, coeff_one, if_neg hn,
    coeff_C_mul, coeff_C_mul, coeff_square] at h6
  simp only [divisorSeries, coeff_mk, Int.coe_castRingHom] at h6
  push_cast at h6
  exact_mod_cast (show 756 * (τ n : ℂ) = 65 * (sigma 11 n : ℂ) + 691 * (sigma 5 n : ℂ)
      - 174132 * (S n : ℂ) by linear_combination h6 / 1008)

end LehmerConvolution

/- Write the convolution as a sum over positive solutions of ax+by=p.
The shear (a,b,x,y) ↦ (a,b+a,x−y,y) matches x>y with a<b. Symmetry
gives the other two triangles. Primality forces x=y=1 or a=b=1 on
the two diagonals, leaving a single sum along a+b=p. -/

namespace LehmerSums

open Finset ArithmeticFunction

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def solutions (p : ℕ) : Finset Quad :=
  let I := Icc 1 p
  (I ×ˢ I ×ˢ I ×ˢ I).filter (fun ⟨a,b,x,y⟩ => a*x+b*y=p)

lemma mem_solutions {p a b x y : ℕ} :
    (a,b,x,y) ∈ solutions p ↔ 0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y ∧ a*x+b*y=p := by
  simp only [solutions, mem_filter, mem_product, mem_Icc]
  constructor
  · omega
  · rintro ⟨ha,hb,hx,hy,_⟩
    have := Nat.le_mul_of_pos_right a hx
    have := Nat.le_mul_of_pos_right b hy
    have := Nat.le_mul_of_pos_left x ha
    have := Nat.le_mul_of_pos_left y hb
    omega

variable {R : Type} [CommRing R]

def wt (c : R) (a b : ℕ) : R := c * ((a:R)^5*(b:R)^5)

lemma split_sum {s : Finset Quad} (u v : Quad → ℕ) (f : Quad → R) :
    ∑ i ∈ s, f i =
      (∑ i ∈ s with u i < v i, f i) + (∑ i ∈ s with v i < u i, f i) +
      (∑ i ∈ s with u i = v i, f i) := by
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | omega | simp_all

lemma swap_sum (p : ℕ) (u v : Quad → ℕ)
    (hu : ∀ a b x y, u (a,b,x,y) = v (b,a,y,x))
    (f : ℕ → ℕ → R) (hf : ∀ a b, f a b = f b a) :
    (∑ i ∈ solutions p with u i < v i, f i.1 i.2.1) =
      ∑ i ∈ solutions p with v i < u i, f i.1 i.2.1 := by
  let flip := fun (i : Quad) => (i.2.1,i.1,i.2.2.2,i.2.2.1)
  have h (i : Quad) : flip i ∈ solutions p ↔ i ∈ solutions p := by
    rcases i with ⟨a,b,x,y⟩
    simp only [flip, mem_solutions]
    omega
  refine sum_bij' (fun i _ => flip i) (fun i _ => flip i) ?_ ?_
    (by intros; rfl) (by intros; rfl) (fun i _ => hf _ _)
  · rintro ⟨a,b,x,y⟩ hi
    rw [mem_filter, h]
    exact ⟨(mem_filter.mp hi).1, by simpa only [flip, hu] using (mem_filter.mp hi).2⟩
  · rintro ⟨a,b,x,y⟩ hi
    rw [mem_filter, h]
    exact ⟨(mem_filter.mp hi).1, by simpa only [flip, hu] using (mem_filter.mp hi).2⟩

variable (c : R) (q : ℕ → ℕ → R)

/-- Euclidean shear exchanges the two triangular regions. We only need the doubled
difference, since the complementary triangle has the same sum. -/
lemma shear (p : ℕ) (ho : p % 2 = 1)
    (hd : ∀ a b : ℕ, a % 2 = 1 ∨ b % 2 = 1 →
      2 * q a (b+a) - 2 * q a b = 2 * wt c a (b+a)) :
    2 * (∑ i ∈ solutions p with i.2.2.2 < i.2.2.1, q i.1 i.2.1) =
    2 * ∑ i ∈ solutions p with i.1 < i.2.1, (q i.1 i.2.1 - wt c i.1 i.2.1) := by
  rw [mul_sum, mul_sum]
  refine sum_bij' (fun ⟨a,b,x,y⟩ _ => (a,b+a,x-y,y))
    (fun ⟨a,b,x,y⟩ _ => (a,b-a,x+y,y)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b,x,y⟩ hi
    have hi2 := (mem_filter.mp hi).2
    dsimp only at hi2
    have hi1 := mem_solutions.mp (mem_filter.mp hi).1
    simp only [mem_filter, mem_solutions]
    rw [Nat.mul_sub, add_mul]
    have := Nat.mul_le_mul_left a hi2.le
    omega
  · rintro ⟨a,b,x,y⟩ hi
    have hi2 := (mem_filter.mp hi).2
    dsimp only at hi2
    have hi1 := mem_solutions.mp (mem_filter.mp hi).1
    simp only [mem_filter, mem_solutions]
    rw [Nat.sub_mul, mul_add]
    have := Nat.mul_le_mul_right y hi2.le
    omega
  · rintro ⟨a,b,x,y⟩ hi
    have hi2 := (mem_filter.mp hi).2
    dsimp only at hi2
    simp only [Prod.mk.injEq, true_and, and_true]
    omega
  · rintro ⟨a,b,x,y⟩ hi
    have hi2 := (mem_filter.mp hi).2
    dsimp only at hi2
    simp only [Prod.mk.injEq, true_and, and_true]
    omega
  · rintro ⟨a,b,x,y⟩ hi
    have he := (mem_solutions.mp (mem_filter.mp hi).1).2.2.2.2
    have hor : a % 2 = 1 ∨ b % 2 = 1 := by
      by_contra! h
      rw [← he, Nat.add_mod, Nat.mul_mod, Nat.mul_mod b y,
        show a % 2 = 0 by omega, show b % 2 = 0 by omega] at ho
      simp at ho
    dsimp only
    linear_combination -(hd a b hor)

lemma equal_factors {p a b c : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (h : a*c+b*c=p) : c = 1 ∧ a+b=p := by
  rw [← add_mul] at h
  have hd : c ∣ p := ⟨a+b, by rw [mul_comm]; exact h.symm⟩
  rcases hp.eq_one_or_self_of_dvd c hd with hc | hc
  · simp [hc] at h
    exact ⟨hc,h⟩
  · rw [hc] at h
    have : a+b = 1 := Nat.mul_right_cancel hp.pos (by simpa using h)
    omega

lemma boundary_xy {p : ℕ} (hp : p.Prime) :
    (∑ i ∈ solutions p with i.2.2.1 = i.2.2.2, q i.1 i.2.1) =
    ∑ a ∈ Ico 1 p, q a (p-a) := by
  have parts {a b x y : ℕ} (h : (a,b,x,y) ∈ (solutions p).filter
      (fun i => i.2.2.1 = i.2.2.2)) : 0 < a ∧ 0 < b ∧ x = 1 ∧ y = 1 ∧ a+b=p := by
    simp only [mem_filter, mem_solutions] at h
    rcases h with ⟨⟨ha,hb,_,_,he⟩,rfl⟩
    have ht := equal_factors hp ha hb he
    exact ⟨ha,hb,ht.1,ht⟩
  refine sum_bij' (fun i _ => i.1) (fun a _ => (a,p-a,1,1)) ?_ ?_ ?_ (by intros; rfl) ?_
  · rintro ⟨a,b,x,y⟩ h
    have ht := parts h
    simp only [mem_Ico]
    omega
  · intro a ha
    have := mem_Ico.mp ha
    simp [mem_solutions]
    omega
  · rintro ⟨a,b,x,y⟩ h
    have ht := parts h
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨a,b,x,y⟩ h
    have ht := parts h
    rw [← ht.2.2.2.2, Nat.add_sub_cancel_left]

lemma boundary_ab {p : ℕ} (hp : p.Prime) :
    (∑ i ∈ solutions p with i.1 = i.2.1, (wt c i.1 i.2.1 - q i.1 i.2.1)) =
    ((p:R)-1)*(wt c 1 1 - q 1 1) := by
  have parts {a b x y : ℕ} (h : (a,b,x,y) ∈ (solutions p).filter
      (fun i => i.1 = i.2.1)) : 0 < x ∧ 0 < y ∧ a = 1 ∧ b = 1 ∧ x+y=p := by
    simp only [mem_filter, mem_solutions] at h
    rcases h with ⟨⟨_,_,hx,hy,he⟩,rfl⟩
    rw [mul_comm _ x, mul_comm _ y] at he
    have ht := equal_factors hp hx hy he
    exact ⟨hx,hy,ht.1,ht⟩
  have ht : (∑ _i ∈ Ico 1 p, (wt c 1 1 - q 1 1)) = ((p:R)-1)*(wt c 1 1 - q 1 1) := by
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [← ht]
  refine sum_bij' (fun i _ => i.2.2.1) (fun x _ => (1,1,x,p-x)) ?_ ?_ ?_ (by intros; rfl) ?_
  · rintro ⟨a,b,x,y⟩ h
    have ht' := parts h
    simp only [mem_Ico]
    omega
  · intro x hx
    have := mem_Ico.mp hx
    simp [mem_solutions]
    omega
  · rintro ⟨a,b,x,y⟩ h
    have ht' := parts h
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨a,b,x,y⟩ h
    have ht' := parts h
    rw [ht'.2.2.1, ht'.2.2.2.1]

lemma total {p : ℕ} (hp : p.Prime) (ho : p % 2 = 1)
    (hq : ∀ a b, q a b = q b a)
    (hd : ∀ a b : ℕ, a % 2 = 1 ∨ b % 2 = 1 →
      2 * q a (b+a) - 2 * q a b = 2 * wt c a (b+a)) :
    ∑ i ∈ solutions p, wt c i.1 i.2.1 =
      (∑ a ∈ Ico 1 p, q a (p-a)) + ((p:R)-1)*(wt c 1 1 - q 1 1) := by
  have hxy := split_sum (s := solutions p) (fun i => i.2.2.1) (fun i => i.2.2.2)
    (fun i => q i.1 i.2.1)
  have hab := split_sum (s := solutions p) (fun i => i.1) (fun i => i.2.1)
    (fun i => wt c i.1 i.2.1 - q i.1 i.2.1)
  have hqp : ∀ a b, wt c a b - q a b = wt c b a - q b a := by
    intros; rw [hq]; unfold wt; ring
  rw [swap_sum p (fun i => i.2.2.1) (fun i => i.2.2.2) (by intros; rfl) q hq,
    ← two_mul, shear c q p ho hd, boundary_xy q hp] at hxy
  have hswap := swap_sum p (fun i => i.2.1) (fun i => i.1) (by intros; rfl)
    (fun a b => wt c a b - q a b) hqp
  rw [hswap, boundary_ab c q hp] at hab
  simp only [sum_sub_distrib] at hab hxy
  linear_combination hab + hxy

lemma conv_sum (p : ℕ) :
    ∑ i ∈ solutions p, wt c i.1 i.2.1 =
      c * ((∑ j ∈ range (p+1), sigma 5 j * sigma 5 (p-j) : ℕ) : R) := by
  have maps : ∀ i ∈ solutions p, i.1*i.2.2.1 ∈ range (p+1) := by
    rintro ⟨a,b,x,y⟩ h
    have := mem_solutions.mp h
    simp only [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to (g := fun i : Quad => i.1*i.2.2.1) maps,
    Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have he : c * (↑(sigma 5 j * sigma 5 (p-j)) : R) =
      ∑ ab ∈ j.divisors ×ˢ (p-j).divisors, wt c ab.1 ab.2 := by
    simp only [sigma_apply, sum_product, wt, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow]
    rw [sum_mul, mul_sum]
    apply sum_congr rfl
    intro a _
    rw [mul_sum, mul_sum]
  rw [he]
  have left {a b x y : ℕ} (hi : (a,b,x,y) ∈ (solutions p).filter
      (fun i => i.1*i.2.2.1 = j)) : 0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y ∧ a*x=j ∧ b*y=p-j := by
    simp only [mem_filter, mem_solutions] at hi
    omega
  have right {a b : ℕ} (hi : (a,b) ∈ j.divisors ×ˢ (p-j).divisors) :
      0 < a ∧ 0 < b ∧ 0 < j / a ∧ 0 < (p-j) / b ∧ a*(j/a)=j ∧ b*((p-j)/b)=p-j := by
    simp only [mem_product, Nat.mem_divisors] at hi
    have h1 := Nat.mul_div_cancel' hi.1.1
    have h2 := Nat.mul_div_cancel' hi.2.1
    have hx := Nat.pos_of_ne_zero hi.1.2
    have hy := Nat.pos_of_ne_zero hi.2.2
    rw [← h1] at hx
    rw [← h2] at hy
    obtain ⟨ha,hx'⟩ := show 0 < a ∧ 0 < j / a from
      ⟨Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hx; omega),
        Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hx; omega)⟩
    obtain ⟨hb,hy'⟩ := show 0 < b ∧ 0 < (p-j) / b from
      ⟨Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hy; omega),
        Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hy; omega)⟩
    exact ⟨ha,hb,hx',hy',h1,h2⟩
  refine sum_bij' (fun i _ => (i.1,i.2.1)) (fun ab _ => (ab.1,ab.2,j/ab.1,(p-j)/ab.2))
    ?_ ?_ ?_ (by intros; rfl) (by intros; rfl)
  · rintro ⟨a,b,x,y⟩ hi
    obtain ⟨ha,hb,hx,hy,h1,h2⟩ := left hi
    simp only [mem_product, Nat.mem_divisors]
    exact ⟨⟨⟨x,h1.symm⟩, by rw [← h1]; positivity⟩,
      ⟨⟨y,h2.symm⟩, by rw [← h2]; positivity⟩⟩
  · rintro ⟨a,b⟩ hi
    have := right hi
    simp only [mem_filter, mem_solutions]
    omega
  · rintro ⟨a,b,x,y⟩ hi
    obtain ⟨ha,hb,hx,hy,h1,h2⟩ := left hi
    simp only [Prod.mk.injEq, true_and]
    constructor
    · rw [← h1, Nat.mul_div_cancel_left _ ha]
    · rw [← h2, Nat.mul_div_cancel_left _ hb]

end LehmerSums

namespace LehmerTwentyFive

open Finset LehmerSums

/-- The product (a^5-a)(b^5-b) vanishes modulo 25. Replacing a^5*b^5 by
a^5*b+a*b^5-a*b gives this symmetric discrete primitive after scaling by 12. -/
def Q (a b : ZMod 25) : ZMod 25 :=
  2*(a^6+b^6)+6*(a^5*b+a*b^5)+5*(a^4*b^2+a^2*b^4)-6*(a^2+a*b+b^2)

def P (a b : ZMod 25) : ZMod 25 := 12*(a^5*b^5)

set_option maxRecDepth 4096 in
lemma diff : ∀ a b : ZMod 25, Q a b - Q a (b-a) = P a b := by decide +kernel

/-- A discrete antiderivative of the boundary polynomial in the first variable.
The factor three is the inverse of the common denominator 42 modulo 25. -/
def F (p x : ZMod 25) : ZMod 25 :=
  3 * (12*x^7 - 42*x^6 + 42*x^5 - 98*x^3 + 126*x^2 - 40*x +
    84*p^6*x - 126*p^5*x^2 + 126*p^5*x + 70*p^4*x^3 - 105*p^4*x^2 + 35*p^4*x +
    42*p^2*x^5 - 105*p^2*x^4 + 70*p^2*x^3 - 259*p^2*x - 42*p*x^6 + 126*p*x^5 -
    105*p*x^4 + 147*p*x^2 - 126*p*x)

set_option maxRecDepth 4096 in
lemma F_step : ∀ p x : ZMod 25, F p (x+1) - F p x = Q x (p-x) := by decide +kernel

lemma complete {p : ℕ} (hp : p.Prime) (ho : p % 2 = 1) :
    12 * ((∑ j ∈ range (p+1), ArithmeticFunction.sigma 5 j *
      ArithmeticFunction.sigma 5 (p-j) : ℕ) : ZMod 25) =
      F p p - F p 1 + ((p:ZMod 25)-1)*4 := by
  let q (a b : ℕ) := Q a b
  have hq : ∀ a b, q a b = q b a := by intros; unfold q Q; ring
  have hd (a b : ℕ) (_ : a % 2 = 1 ∨ b % 2 = 1) :
      2 * q a (b+a) - 2 * q a b = 2 * wt 12 a (b+a) := by
    change 2 * Q a ↑(b+a) - 2 * Q a b = 2 * P a ↑(b+a)
    rw [← mul_sub, Nat.cast_add, ← diff, add_sub_cancel_right]
  have hb : ∑ a ∈ Ico 1 p, q a (p-a) = F p p - F p 1 := by
    have hs := sum_Ico_sub (fun a : ℕ => F p a) hp.one_lt.le
    rw [Nat.cast_one] at hs
    rw [← hs]
    apply sum_congr rfl
    intro a ha
    have := mem_Ico.mp ha
    simp only [q, Nat.cast_sub (by omega : a ≤ p), Nat.cast_add, Nat.cast_one, F_step]
  have he : wt 12 1 1 - q 1 1 = 4 := by unfold q; decide
  rw [← conv_sum, total 12 q hp ho hq hd, he, hb]

end LehmerTwentyFive

namespace LehmerDyadic

open LehmerSums Finset

/-- A primitive of 12 a^5 b^5 along the shear b ↦ b+a. The last term makes
the choice of the odd argument immaterial after doubling modulo 2048. -/
def raw (a b : ZMod 2048) : ZMod 2048 :=
  2*a^4*b^6 + 6*a^5*b^5 + 5*a^6*b^4 - a^8*b^2 + a^2*(a^2-1)^3

lemma odd_sq {a : ℕ} (ha : a % 2 = 1) : ∃ s : ZMod 2048, (a:ZMod 2048)^2 = 1+8*s := by
  have hh : (a:ZMod 8)^2 = 1 :=
    (show ∀ x : ZMod 8, x.val % 2 = 1 → x^2 = 1 by decide) a (by rw [ZMod.val_natCast]; omega)
  obtain ⟨s,hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((a:ℤ)^2-1) 8).mp
    (by push_cast; exact sub_eq_zero.mpr hh)
  refine ⟨s, ?_⟩
  have he : (a:ℤ)^2 = 1+8*s := by omega
  exact_mod_cast congrArg (Int.castRingHom (ZMod 2048)) he

set_option maxRecDepth 8192 in
lemma cube : ∀ x : ZMod 2048, 1024 * x^3 = 1024 * x := by decide +kernel

lemma odd_swap {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    2 * raw a b = 2 * raw b a := by
  obtain ⟨s, hs⟩ := odd_sq ha
  obtain ⟨t, ht⟩ := odd_sq hb
  have key (x y : ZMod 2048) : 1024 * ((1 + 8*x) * y) = 1024*y := by
    rw [← mul_assoc, mul_add, mul_one, ← mul_assoc, show (1024 : ZMod 2048)*8=0 by decide,
      zero_mul, add_zero]
  have h (a b : ZMod 2048) : 2 * raw a b - 2 * raw b a =
      2 * (a^2 * (a^2-1)^3 - b^2 * (b^2-1)^3 - a^2*b^2*(a^2-b^2)^3) := by
    unfold raw
    ring
  apply sub_eq_zero.mp
  rw [h,hs,ht]
  calc
    _ = 1024*((1+8*s)*s^3) - 1024*((1+8*t)*t^3) -
      1024*((1+8*s)*((1+8*t)*(s-t)^3)) := by ring
    _ = 0 := by rw [key, key, key, key, cube, cube, cube]; ring

def q (a b : ℕ) : ZMod 2048 :=
  if a % 2 = 1 then
    if b % 2 = 1 then raw (min a b : ℕ) (max a b : ℕ) else raw a b
  else if b % 2 = 1 then raw b a else 0

lemma symm (a b : ℕ) : q a b = q b a := by
  unfold q
  rw [min_comm, max_comm]
  split_ifs <;> rfl

lemma odd_first (a b : ℕ) (ha : a % 2 = 1) : 2 * q a b = 2 * raw a b := by
  rw [q, if_pos ha]
  split_ifs with hb
  · rcases le_total a b with h|h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, odd_swap hb ha]
  · rfl

lemma shear_diff (a b : ℕ) (hor : a % 2 = 1 ∨ b % 2 = 1) :
    2 * q a (b+a) - 2 * q a b = 2 * wt 12 a (b+a) := by
  rcases hor with ha | hb
  · rw [odd_first _ _ ha, odd_first _ _ ha, wt, Nat.cast_add]
    unfold raw
    ring
  · by_cases ha : a % 2 = 1
    · rw [odd_first _ _ ha, odd_first _ _ ha, wt, Nat.cast_add]
      unfold raw
      ring
    have hab : (b+a) % 2 = 1 := by omega
    rw [symm a (b+a), symm a b, odd_first _ _ hab, odd_first _ _ hb]
    have hs := odd_swap hab hb
    rw [Nat.cast_add] at hs
    rw [wt, Nat.cast_add]
    unfold raw at *
    linear_combination hs

/-- A discrete primitive of 315 times the boundary term at the odd index 2x+1. -/
def F (n x : ZMod 2048) : ZMod 2048 :=
  n^6 * (129024*x^5 - 107520*x^3 + 18816*x^1) +
    n^5 * (-322560*x^6 + 387072*x^5 + 403200*x^4 - 322560*x^3 - 141120*x^2 + 56448*x^1) +
    n^4 * (230400*x^7 - 806400*x^6 + 80640*x^5 + 1008000*x^4 - 168000*x^3 - 352800*x^2 + 33360*x^1) +
    n^3 * (460800*x^7 - 806400*x^6 - 483840*x^5 + 1008000*x^4 + 201600*x^3 - 352800*x^2 - 27360*x^1) +
    n^2 * (-35840*x^9 + 453120*x^7 - 403200*x^6 - 615552*x^5 + 504000*x^4 + 321440*x^3 - 176400*x^2 - 48828*x^1) +
    n^1 * (-35840*x^9 + 222720*x^7 - 100800*x^6 - 309120*x^5 + 126000*x^4 + 166880*x^3 - 44100*x^2 - 25740*x^1) +
    n^0 * (5760*x^7 - 10080*x^6 - 5040*x^5 + 12600*x^4 + 1260*x^3 - 4410*x^2 - 90*x^1)

set_option maxHeartbeats 1800000 in
lemma step (n x : ZMod 2048) :
    F n (x+1) - F n x = 315 * raw (2*x+1) (2*n-2*x) := by
  unfold F raw
  ring

lemma pairs (f : ℕ → ZMod 2048) (n : ℕ) :
    (∑ j ∈ Ico 1 (2*n+1), f j) =
      (∑ i ∈ range n, f (2*i+1)) + ∑ i ∈ range n, f (2*i+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*n.succ + 1 = 2*n+2+1 by omega,
      sum_Ico_succ_top (by omega : 1 ≤ 2*n+2),
      sum_Ico_succ_top (by omega : 1 ≤ 2*n+1), ih, sum_range_succ, sum_range_succ]
    ring

lemma front (n : ℕ) :
    315 * (∑ a ∈ Ico 1 (2*n+1), q a (2*n+1-a)) = 2 * F n n := by
  let f (i : ℕ) := q (2*i+1) (2*n+1-(2*i+1))
  have he : (∑ i ∈ range n, q (2*i+2) (2*n+1-(2*i+2))) = ∑ i ∈ range n, f i := by
    rw [← sum_range_reflect f]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    dsimp only [f]
    rw [symm (2*i+2)]
    congr 1 <;> omega
  have hf : 315 * (∑ i ∈ range n, f i) = F n n := by
    have hs := sum_range_sub (fun i : ℕ => F n i) n
    have h0 : F n 0 = 0 := by simp [F]
    rw [Nat.cast_zero, h0, sub_zero] at hs
    rw [← hs, mul_sum]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    dsimp only [f]
    rw [q, if_pos (by omega), if_neg (by omega), Nat.cast_add i 1, Nat.cast_one, step]
    rw [show 2*n+1-(2*i+1) = 2*n-2*i by omega, Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [pairs, he]
  change 315 * ((∑ i ∈ range n, f i) + ∑ i ∈ range n, f i) = _
  rw [mul_add, hf, two_mul]

lemma boundary {n : ℕ} (hp : Nat.Prime (2*n+1)) :
    315 * (12 * ((∑ j ∈ range (2*n+1+1), ArithmeticFunction.sigma 5 j *
      ArithmeticFunction.sigma 5 (2*n+1-j) : ℕ) : ZMod 2048)) = 2 * F n n := by
  have h : wt 12 1 1 - q 1 1 = 0 := by decide
  rw [← conv_sum, total 12 q hp (by omega) symm shear_diff, h, mul_zero, add_zero, front]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Only eight lifts of the old residue modulo 64 occur modulo 512. -/
lemma check_residue : ∀ x : ZMod 2048, x.val % 32 = 31 →
    315 * (65*(1+(2*x+1)^11) + 691*(1+(2*x+1)^5)) - 14511 * (2 * F x x) = 0 →
    (2*x+1).val % 512 = 511 := by decide +kernel

end LehmerDyadic

namespace LehmerTwentyFive

open RamanujanTau LehmerConvolution

set_option maxRecDepth 4096 in
lemma tau_at_four {p : ℕ} (hp : p.Prime) (h5 : p % 5 = 4) :
    (τ p : ZMod 25) = (p : ZMod 25) + 1 := by
  have hc : 12 * (S p : ZMod 25) =
      F p p - F p 1 + ((p:ZMod 25)-1)*4 := complete hp (hp.eq_two_or_odd.resolve_left (by omega))
  have he := identity hp.ne_zero
  rw [LehmerSteps.sigma_prime hp, LehmerSteps.sigma_prime hp] at he
  have ht := congrArg (Int.castRingHom (ZMod 25)) he
  simp only [Int.coe_castRingHom] at ht
  push_cast at ht
  have tab : ∀ x : ZMod 25, x.val % 5 = 4 →
      65*(1+x^11) + 691*(1+x^5) - 14511*(F x x - F x 1 + (x-1)*4) =
        756*(x+1) := by decide +kernel
  have hx : (p : ZMod 25).val % 5 = 4 := by
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25), h5]
  have h1 : (21 : ZMod 25) * 756 = 1 := by decide
  have heq : (756 : ZMod 25) * (τ p : ZMod 25) = 756 * ((p:ZMod 25)+1) := by
    linear_combination ht + tab p hx - 14511 * hc
  rw [← one_mul (τ p : ZMod 25), ← h1, mul_assoc, heq, ← mul_assoc, h1, one_mul]

theorem first_value : (τ 13930559 : ZMod 25) = 10 := by
  rw [tau_at_four (by norm_num) (by decide)]
  decide

end LehmerTwentyFive

namespace LehmerDyadic

open RamanujanTau LehmerConvolution

/-- A prime zero in the previous class modulo 64 is minus one modulo 512. -/
lemma refine_zero {p : ℕ} (hp : p.Prime) (hr : p % 64 = 63) (hz : τ p = 0) :
    p % 512 = 511 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = 2*n+1 := ⟨p/2, by omega⟩
  have hc : 315 * (12 * (S (2*n+1) : ZMod 2048)) = 2 * F n n := boundary hp
  have he := identity hp.ne_zero
  rw [hz, LehmerSteps.sigma_prime hp, LehmerSteps.sigma_prime hp] at he
  have ht := congrArg (Int.castRingHom (ZMod 2048)) he
  simp only [Int.coe_castRingHom] at ht
  push_cast at ht
  have hh : 315 * (65*(1+(2*(n:ZMod 2048)+1)^11) + 691*(1+(2*(n:ZMod 2048)+1)^5))
      - 14511 * (2 * F n n) = 0 := by
    linear_combination -315 * ht + 14511 * hc
  have h := check_residue n (by rw [ZMod.val_natCast]; omega) hh
  have hx : ((↑(2*n+1) : ZMod 2048).val) % 512 = 511 := by
    push_cast
    exact h
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 512 ∣ 2048)] at hx
  exact hx

lemma lower {p : ℕ} (hp : p.Prime) (hr : p % 79603200 = 79603199)
    (h7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) : 557222399 ≤ p := by
  by_contra! hlt
  have hk : p / 79603200 ≤ 5 := by omega
  have hd := Nat.mod_add_div p 79603200
  have hc : p = 318412799 ∨ p = 398015999 := by
    interval_cases hq : p / 79603200 <;> omega
  rcases hc with rfl | rfl
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 157 ∣ 318412799) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 103 ∣ 398015999) (by decide) (by decide) hp

end LehmerDyadic

namespace LehmerCheck

open RamanujanTau

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
/-- The new lower endpoint satisfies every condition of the residual hypothesis. -/
theorem new_first_candidate : Nat.Prime 557222399 ∧ 557222399 % 79603200 = 79603199 ∧
    557222399 % 7 = 6 ∧ (τ 557222399 : ZMod 23) = 0 := by
  refine ⟨by norm_num, by decide, by decide, ?_⟩
  apply OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1.nonsquare_mod23
  decide +kernel

/-- Arbitrarily large primes still pass the strengthened sieve. -/
theorem arbitrarily_large_survivors (N : ℕ) : ∃ p > N, p.Prime ∧ 557222399 ≤ p ∧
    p % 79603200 = 79603199 ∧ p % 7 = 6 ∧ (τ p : ZMod 23) = 0 := by
  obtain ⟨p, hlo, hp, hr⟩ := Nat.forall_exists_prime_gt_and_modEq (max N 557222399)
    (q := 12816115200) (a := 12816115199) (by decide) (by decide)
  have h23 : p % 23 = 22 := hr.of_dvd (by decide : 23 ∣ 12816115200)
  refine ⟨p, by omega, hp, by omega, hr.of_dvd (by decide : 79603200 ∣ 12816115200),
    hr.of_dvd (by decide : 7 ∣ 12816115200), ?_⟩
  apply OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1.nonsquare_mod23
  rw [← ZMod.natCast_mod p 23, h23]
  decide +kernel

end LehmerCheck

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro p hp hlo hr hz
  obtain ⟨h5, h7⟩ := residues hp (by omega) hz
  have hbase : p ≡ 66335 [MOD 66336] := hr
  have h64 := LehmerParity.residue64_of_zero hp (hbase.of_dvd (by decide : 8 ∣ 66336)) hz
  have h512 := LehmerDyadic.refine_zero hp h64 hz
  have h691 : p % 691 = 690 := hbase.of_dvd (by decide : 691 ∣ 66336)
  have h3 : p % 3 = 2 := hbase.of_dvd (by decide : 3 ∣ 66336)
  have ht := LehmerNine.tau_mod_nine hp h3
  rw [hz, Int.cast_zero] at ht
  have h9 : p % 9 = 8 :=
    (show ∀ x : ZMod 9, 0 = x + 1 → x.val = 8 by decide) p ht
  have ht25 := LehmerTwentyFive.tau_at_four hp h5
  rw [hz, Int.cast_zero] at ht25
  have h25 : p % 25 = 24 :=
    (show ∀ x : ZMod 25, 0 = x + 1 → x.val = 24 by decide) p ht25
  have ha : p ≡ 79603199 [MOD 512 * 691] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 512 691)).mp ⟨h512,h691⟩
  have hb : p ≡ 79603199 [MOD 9 * 25] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 25)).mp ⟨h9,h25⟩
  have hnew : p ≡ 79603199 [MOD (512 * 691) * (9 * 25)] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (512*691) (9*25))).mp ⟨ha,hb⟩
  exact ⟨LehmerDyadic.lower hp hnew h7, hnew, h7⟩

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 Dony Zulkarnaen
https://github.com/picodozbotdoz/math-proof1

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
