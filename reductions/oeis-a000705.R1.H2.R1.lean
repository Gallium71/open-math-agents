import OMAReductions.R_oeis_a000705_R1

namespace OMA.R_oeis_a000705_R1_H2_R1

open Real Set

theorem log_secant_decreasing :
    StrictAntiOn (fun t : ℝ => log t / (t - 1)) (Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · intro t ht
    have h : 1 < t := ht
    fun_prop (disch := grind)
  intro t ht
  have h : 1 < t := interior_subset ht
  have ht0 : 0 < t := by linarith
  have D := (hasDerivAt_log ht0.ne').div
    ((hasDerivAt_id t).sub_const 1) (by simpa using sub_ne_zero.mpr h.ne')
  rw [show deriv (fun t : ℝ => log t / (t - 1)) t = _ from D.deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero (by simpa using sub_ne_zero.mpr h.ne'))
  have hlog := log_lt_sub_one_of_pos (inv_pos.mpr ht0) (by simp [h.ne'])
  rw [log_inv] at hlog
  simp only [id_eq, mul_one]
  nlinarith [inv_mul_cancel₀ ht0.ne']

theorem log_midpoint_increasing :
    StrictMonoOn (fun t : ℝ => (t + 1) * log t / (t - 1)) (Ioi 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro t ht
    have h : 1 < t := ht
    fun_prop (disch := grind)
  intro t ht
  have h : 1 < t := interior_subset ht
  have ht0 : 0 < t := by linarith
  have D := (((hasDerivAt_id t).add_const 1).mul (hasDerivAt_log ht0.ne')).div
    ((hasDerivAt_id t).sub_const 1) (by simpa using sub_ne_zero.mpr h.ne')
  rw [show deriv (fun t : ℝ => (t + 1) * log t / (t - 1)) t = _ from D.deriv]
  apply div_pos _ (sq_pos_of_ne_zero (by simpa using sub_ne_zero.mpr h.ne'))
  have hs := self_lt_sinh_iff.mpr (log_pos h)
  rw [sinh_eq, exp_neg, exp_log ht0] at hs
  simp only [id_eq, one_mul, mul_one, Pi.mul_apply]
  nlinarith [congrArg (fun z : ℝ => z * t) (inv_mul_cancel₀ ht0.ne')]

/-- A collision forces two strict inequalities involving ordinary natural powers. -/
theorem collision_window {p q a b : ℕ} {e : ℝ}
    (hp : 0 < p) (hpq : p < q) (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (hpa : (p : ℝ) ^ e = ((a : ℝ) + 1) / a)
    (hqb : (q : ℝ) ^ e = ((b : ℝ) + 1) / b) :
    q ^ b < p ^ a ∧ p ^ (2*a+1) < q ^ (2*b+1) := by
  let u := ((a : ℝ) + 1) / a
  let v := ((b : ℝ) + 1) / b
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hp.trans hpq
  have hu : 1 < u := (lt_div_iff₀ ha').mpr (by linarith)
  have hv : 1 < v := (lt_div_iff₀ hb').mpr (by linarith)
  have huv : u < v := by
    rw [show u = (p : ℝ)^e from hpa.symm, show v = (q : ℝ)^e from hqb.symm]
    exact rpow_lt_rpow hp'.le (by exact_mod_cast hpq) he
  have U : u - 1 = (a : ℝ)⁻¹ := by dsimp [u]; field_simp; ring
  have V : v - 1 = (b : ℝ)⁻¹ := by dsimp [v]; field_simp; ring
  have P : log u = e * log p := (congrArg log hpa.symm).trans (log_rpow hp' e)
  have Q : log v = e * log q := (congrArg log hqb.symm).trans (log_rpow hq' e)
  have L := log_secant_decreasing (show u ∈ Ioi 1 from hu) (show v ∈ Ioi 1 from hv) huv
  have R := log_midpoint_increasing (show u ∈ Ioi 1 from hu) (show v ∈ Ioi 1 from hv) huv
  dsimp only at L R
  rw [U, V, div_inv_eq_mul, div_inv_eq_mul, P, Q] at L R
  have ua : u * a = (a : ℝ) + 1 := div_mul_cancel₀ _ ha'.ne'
  have vb : v * b = (b : ℝ) + 1 := div_mul_cancel₀ _ hb'.ne'
  have ll : e * (b * log q) < e * (a * log p) := by linarith only [L]
  have rr : e * ((2*a+1 : ℝ) * log p) < e * ((2*b+1 : ℝ) * log q) := by
    nlinarith only [R, congrArg (fun z : ℝ => z * (e * log p)) ua,
      congrArg (fun z : ℝ => z * (e * log q)) vb]
  have power_lt {i j k l : ℕ} (hi : 0 < (i : ℝ)) (hk : 0 < (k : ℝ))
      (h : (j : ℝ) * log i < (l : ℝ) * log k) : i^j < k^l := by
    rw [← log_pow, ← log_pow, log_lt_log_iff (pow_pos hi _) (pow_pos hk _)] at h
    exact_mod_cast h
  exact ⟨power_lt hq' hp' ((mul_lt_mul_iff_right₀ he).mp ll),
    power_lt hp' hq' (by simpa using (mul_lt_mul_iff_right₀ he).mp rr)⟩

/-- A rational cut on the real threshold is an exact comparison of integers. -/
theorem threshold_cut {p a : ℕ} {e : ℝ} (hp : 1 < p) (ha : 0 < a)
    (h : (p : ℝ)^e = ((a : ℝ) + 1) / a) (m n : ℕ) :
    (a+1)^n < p^m * a^n ↔ e * (n : ℝ) < (m : ℝ) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  rw [← rpow_lt_rpow_left_iff hp', rpow_mul_natCast (by linarith : 0 ≤ (p : ℝ)),
    rpow_natCast, h, div_pow, div_lt_iff₀ (pow_pos ha' n)]
  exact_mod_cast Iff.rfl

/-- At or above 1/6, the candidates fit in a fixed finite rectangle. -/
theorem sixth_bounds {p a : ℕ} {e : ℝ} (hp : 1 < p) (ha : 0 < a)
    (h : (p : ℝ)^e = ((a : ℝ) + 1) / a) (he : 1 ≤ 6*e) :
    p < 65 ∧ a < 9 ∧ p * a^6 ≤ (a+1)^6 := by
  have cut := (threshold_cut hp ha h 1 6).not
  have hpa : p * a^6 ≤ (a+1)^6 := by
    simpa using cut.mpr (by push_cast; linarith)
  have hu := hpa.trans (Nat.pow_le_pow_left (by omega : a+1 ≤ 2*a) 6)
  rw [mul_pow] at hu
  have hmax := Nat.le_of_mul_le_mul_right hu (pow_pos ha 6)
  refine ⟨by norm_num at hmax; omega, ?_, hpa⟩
  by_contra! hn
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hh := (Nat.mul_le_mul_right ((9+t)^6) (by omega : 2 ≤ p)).trans hpa
  ring_nf at hh
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The rational cuts distinguish every prime threshold at or above 1/6. -/
theorem no_collision_above_sixth {p q a b : ℕ} {e : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b)
    (hpa : (p : ℝ)^e = ((a : ℝ) + 1) / a)
    (hqb : (q : ℝ)^e = ((b : ℝ) + 1) / b) : 6*e < 1 := by
  by_contra! he
  let candidates : List (ℕ × ℕ) :=
    [(61,1),(11,2),(2,8),(59,1),(53,1),(5,3),(47,1),(43,1),
     (41,1),(37,1),(2,7),(31,1),(3,4),(29,1),(7,2),(23,1),
     (2,6),(19,1),(17,1),(5,2),(3,3),(2,5),(13,1),(11,1),
     (2,4),(7,1),(3,2),(2,3),(5,1),(2,2),(3,1),(2,1)]
  let cuts : List (ℕ × ℕ) :=
    [(12,71),(9,53),(26,153),(4,23),(3,17),(7,39),(2,11),(5,27),
     (3,16),(5,26),(1,5),(14,69),(8,39),(5,24),(3,14),(2,9),
     (3,13),(5,21),(1,4),(6,23),(11,42),(4,15),(2,7),(3,10),
     (1,3),(4,11),(2,5),(3,7),(1,2),(3,5),(2,3)]
  let key (z : ℕ × ℕ) := (cuts.filter fun c =>
    decide ((z.2+1)^c.2 < z.1^c.1 * z.2^c.2)).length
  have cover : ∀ i : Fin 65, ∀ j : Fin 9, i.val.Prime → 0 < j.val →
      i.val * j.val^6 ≤ (j.val+1)^6 → (i.val,j.val) ∈ candidates := by
    decide
  have unique : (candidates.map key).Nodup := by decide
  have mem {r n : ℕ} (hr : r.Prime) (hn : 0 < n)
      (h : (r : ℝ)^e = ((n : ℝ)+1)/n) : (r,n) ∈ candidates := by
    obtain ⟨hr',hn',hc⟩ := sixth_bounds hr.one_lt hn h he
    exact cover ⟨r,hr'⟩ ⟨n,hn'⟩ hr hn hc
  apply hpq
  apply congrArg Prod.fst (List.inj_on_of_nodup_map unique (mem hp ha hpa) (mem hq hb hqb) ?_)
  apply congrArg List.length
  apply List.filter_congr
  intro c _
  simp only [decide_eq_decide]
  exact (threshold_cut hp.one_lt ha hpa c.1 c.2).trans
    (threshold_cut hq.one_lt hb hqb c.1 c.2).symm

/-- Integer endpoint: separate a proper fraction threshold from the threshold at 2. -/
def H1 : Prop :=
  ∀ p q a : ℕ, p.Prime → q.Prime → p < q → 1 < a → 64 < q →
    (a+1)^6 < p * a^6 → q < p^a → p^(2*a+1) < q^3 →
    ∃ m n : ℕ, ¬ ((a+1)^n < p^m * a^n ↔ 2^n < q^m)

/-- Interior: distinguish the rational cuts of two proper fraction thresholds. -/
def H2 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p < q → 1 < b → b < a →
    (a+1)^6 < p * a^6 → (b+1)^6 < q * b^6 →
    q^b < p^a → p^(2*a+1) < q^(2*b+1) →
    ∃ m n : ℕ, ¬ ((a+1)^n < p^m * a^n ↔ (b+1)^n < q^m * b^n)

theorem main : H1 → H2 → OMA.R_oeis_a000705_R1.H2 := by
  intro boundary interior_case p q a b hp hq hpq ha hb e he hpa hqb
  have ordered {r s i j : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r < s)
      (hi : 0 < i) (hj : 0 < j)
      (hx : (r : ℝ)^e = ((i : ℝ)+1)/i) (hy : (s : ℝ)^e = ((j : ℝ)+1)/j) : False := by
    have small := no_collision_above_sixth hr hs hrs.ne hi hj hx hy
    have below {v k : ℕ} (hv : v.Prime) (hk : 0 < k)
        (h : (v : ℝ)^e = ((k : ℝ)+1)/k) : (k+1)^6 < v*k^6 := by
      simpa using (threshold_cut hv.one_lt hk h 1 6).mpr (by push_cast; linarith)
    obtain ⟨lower,upper⟩ := collision_window hr.pos hrs hi hj he hx hy
    have hji : j < i := by
      by_contra! hij
      exact lower.not_ge ((Nat.pow_le_pow_right hr.pos hij).trans
        (Nat.pow_le_pow_left hrs.le j))
    have same (m n : ℕ) := (threshold_cut hr.one_lt hi hx m n).trans
      (threshold_cut hs.one_lt hj hy m n).symm
    by_cases hone : j = 1
    · subst j
      have hs64 : 64 < s := by simpa using below hs hj hy
      obtain ⟨m,n,cut⟩ := boundary r s i hr hs hrs hji hs64 (below hr hi hx)
        (by simpa using lower) (by simpa using upper)
      exact cut (by simpa using same m n)
    · obtain ⟨m,n,cut⟩ := interior_case r s i j hr hs hrs (by omega) hji
        (below hr hi hx) (below hs hj hy) lower upper
      exact cut (same m n)
  rcases lt_or_gt_of_ne hpq with h | h
  · exact ordered hp hq h ha hb hpa hqb
  · exact ordered hq hp h hb ha hqb hpa

end OMA.R_oeis_a000705_R1_H2_R1
