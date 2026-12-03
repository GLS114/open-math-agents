import OMAStatements.S_mo_470988

namespace RadialLowerBound
open Finset Polynomial

/-- A bound on the sampled polynomial controls each coefficient, with a constant
depending only on the nodes and the coefficient index. -/
theorem coefficient_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v : ι → ℝ) (hv : Set.InjOn v (s : Set ι)) (P : ℝ[X])
    (hdeg : P.degree < s.card) (k : ℕ) (B : ℝ)
    (hB : ∀ i ∈ s, |P.eval (v i)| ≤ B) :
    |P.coeff k| ≤ (∑ i ∈ s, |(Lagrange.basis s v i).coeff k|) * B := by
  have he := congrArg (fun Q : ℝ[X] => Q.coeff k) (Lagrange.eq_interpolate hv hdeg)
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul] at he
  rw [he, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hB i hi) (abs_nonneg _)

/-- Absorb a uniform Taylor error into the lower bound. -/
theorem absorb_remainder {r m K L F : ℝ} {N : ℕ} (hr : 0 ≤ r) (hK : 0 < K)
    (hsmall : K * L * r ≤ m / 2)
    (h : m * r ^ N ≤ K * (F + L * r ^ (N + 1))) :
    (m / (2 * K)) * r ^ N ≤ F := by
  have h' := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hr N)
  rw [pow_succ] at h
  have hKF : m * r ^ N / 2 ≤ K * F := by linarith [h, h']
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 2 * K)]
  linarith

end RadialLowerBound

namespace RadialProof
open Finset Polynomial Filter Metric
open scoped Topology
abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev Series := FormalMultilinearSeries ℝ E ℝ
private def jet (p : Series) (k : ℕ) (u : E) := p k (fun _ => u)

private lemma jet_cont (p : Series) (k : ℕ) : Continuous (jet p k) :=
  (p k).cont.comp (continuous_pi fun _ => continuous_id)

private lemma jet_scale (p : Series) (k : ℕ) (t : ℝ) (u : E) :
    jet p k (t • u) = t^k * jet p k u := by
  simpa [jet, smul_eq_mul] using (p k).map_smul_univ (fun _ => t) (fun _ => u)

/-- Analyticity and strict radial growth exclude flat rays. Compactness bounds their orders. -/
private lemma finite_order {δ : ℝ} {f : E → ℝ} {p : Series} (hδ : 0 < δ)
    (hf : HasFPowerSeriesAt f p 0) (hz : f 0 = 0)
    (hm : ∀ v : E, ‖v‖ = 1 → StrictMonoOn (fun r : ℝ => f (r • v)) (Set.Icc 0 δ)) :
    ∃ N : ℕ, 0 < N ∧ ∀ u : E, ‖u‖ = 1 → ∃ k ≤ N, jet p k u ≠ 0 := by
  classical
  have someOrder (u : E) (hu : ‖u‖ = 1) : ∃ k, jet p k u ≠ 0 := by
    by_contra! hall
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hf.eventually_hasSum
    let t := min δ ε / 2
    have ht : 0 < t := by dsimp [t]; positivity
    have htd : t ≤ δ := by dsimp [t]; linarith [min_le_left δ ε]
    have hte : t < ε := by dsimp [t]; linarith [min_le_right δ ε]
    have hs := hball (y := t • u) (by simpa [dist_zero_right, norm_smul, hu, abs_of_pos ht] using hte)
    have zeroTerm (k : ℕ) : p k (fun _ => t • u) = 0 := by
      change jet p k (t • u) = 0
      rw [jet_scale, hall, mul_zero]
    simp only [zeroTerm, zero_add] at hs
    have htzero : f (t • u) = 0 := hs.unique hasSum_zero
    have hpos := hm u hu (show (0:ℝ) ∈ Set.Icc 0 δ from ⟨le_rfl,hδ.le⟩) ⟨ht.le,htd⟩ ht
    simp [hz, htzero] at hpos
  let U (k : ℕ) : Set E := {v | jet p k v ≠ 0}
  obtain ⟨indices, hcover⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover U
    (fun k => isOpen_ne_fun (jet_cont p k) continuous_const) (by
      intro u hu
      obtain ⟨k,hk⟩ := someOrder u (by simpa [Metric.mem_sphere] using hu)
      exact Set.mem_iUnion.mpr ⟨k,hk⟩)
  refine ⟨indices.sup id + 1, by omega, ?_⟩
  intro u hu
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (hcover (by simpa [Metric.mem_sphere] using hu))
  obtain ⟨hki,hku⟩ := Set.mem_iUnion.mp hk
  exact ⟨k,(Finset.le_sup (f := id) hki).trans (Nat.le_succ _),hku⟩

/-- The sum of the absolute Taylor coefficients has a uniform positive lower bound. -/
private lemma jet_gap (p : Series) (N : ℕ)
    (orders : ∀ u : E, ‖u‖ = 1 → ∃ k ≤ N, jet p k u ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ u : E, ‖u‖ = 1 → m ≤ ∑ k ∈ range (N+1), |jet p k u| := by
  classical
  let A (u : E) := ∑ k ∈ range (N+1), |jet p k u|
  have hc : Continuous A := continuous_finsetSum _ fun k _ => (jet_cont p k).abs
  by_cases hne : (Metric.sphere (0:E) 1).Nonempty
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn hne hc.continuousOn
    obtain ⟨k,hk,hj⟩ := orders u (by simpa [Metric.mem_sphere] using hu)
    refine ⟨A u, ?_, fun v hv => hmin (by simpa [Metric.mem_sphere] using hv)⟩
    exact (abs_pos.mpr hj).trans_le (single_le_sum (f := fun j => |jet p j u|)
      (fun j _ => abs_nonneg _) (mem_range.mpr (by omega : k < N+1)))
  · exact ⟨1,one_pos,fun u hu => (hne ⟨u,by simpa [Metric.mem_sphere] using hu⟩).elim⟩

/-- Sample the rescaled polynomial at N + 1 fixed nodes and sum the coefficient bounds. -/
private lemma sample_estimate (N : ℕ) : ∃ K : ℝ, 0 < K ∧
    ∀ (a : ℕ → ℝ) (B r : ℝ), 0 ≤ r → r ≤ 1 →
    (∀ t : ℝ, t ∈ Set.Icc 0 1 → |∑ k ∈ range (N+1), a k * (t*r)^k| ≤ B) →
    (∑ k ∈ range (N+1), |a k|) * r^N ≤ K * B := by
  classical
  let s := range (N+1)
  let v (i : ℕ) : ℝ := i / ((N:ℝ)+1)
  have den : 0 < (N:ℝ)+1 := by positivity
  have hv : Set.InjOn v (s : Set ℕ) := by
    intro i _ j _ hij
    dsimp [v] at hij
    exact_mod_cast (div_left_inj' den.ne').mp hij
  let W (k : ℕ) := ∑ i ∈ s, |(Lagrange.basis s v i).coeff k|
  refine ⟨1 + ∑ k ∈ s, W k, by dsimp [W]; positivity, ?_⟩
  intro a B r hr hr1 sample
  have hB : 0 ≤ B := (abs_nonneg _).trans (sample 0 ⟨le_rfl,zero_le_one⟩)
  let P : ℝ[X] := ∑ k ∈ s, monomial k (a k * r^k)
  have hdeg : P.degree < s.card := by
    apply lt_of_le_of_lt degree_le_natDegree
    apply WithBot.coe_lt_coe.mpr
    rw [show s.card = N+1 by simp [s]]
    apply Nat.lt_succ_of_le
    exact natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_monomial_le (a k * r^k)).trans (Nat.le_of_lt_succ (mem_range.mp hk))
  have bounds (i : ℕ) (hi : i ∈ s) : |P.eval (v i)| ≤ B := by
    have hi' : (i : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    have h := sample (v i) ⟨by dsimp [v]; positivity, (div_le_one den).mpr (by linarith)⟩
    simpa [P,s,eval_finsetSum,eval_monomial,mul_pow,mul_comm,mul_left_comm,mul_assoc] using h
  calc
    _ = ∑ k ∈ s, |a k| * r^N := by rw [sum_mul]
    _ ≤ ∑ k ∈ s, W k * B := by
      apply sum_le_sum
      intro k hk
      have h := RadialLowerBound.coefficient_bound s v hv P hdeg k B bounds
      have hc : P.coeff k = a k * r^k := by simp [P,finsetSum_coeff,coeff_monomial,hk]
      rw [hc,abs_mul,abs_of_nonneg (pow_nonneg hr _)] at h
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr1
        (Nat.le_of_lt_succ (mem_range.mp hk))) (abs_nonneg _)).trans h
    _ ≤ _ := by rw [← sum_mul,add_mul,one_mul]; linarith

private lemma fixed_order {δ : ℝ} {f : E → ℝ} {p : Series} {N : ℕ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hf : HasFPowerSeriesAt f p 0) (hz : f 0 = 0)
    (hm : ∀ v : E, ‖v‖ = 1 → StrictMonoOn (fun r : ℝ => f (r • v)) (Set.Icc 0 δ))
    (hN : 0 < N) (orders : ∀ u : E, ‖u‖ = 1 → ∃ k ≤ N, jet p k u ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, ‖x‖ ≤ δ → c * ‖x‖^N ≤ f x := by
  obtain ⟨K,hK,samples⟩ := sample_estimate N
  obtain ⟨m,hmpos,hgap⟩ := jet_gap p N orders
  obtain ⟨L,hL,hTaylor⟩ := (hf.isBigO_sub_partialSum_pow (N+1)).exists_pos
  obtain ⟨ε,hε,approx⟩ := Metric.eventually_nhds_iff.mp hTaylor.bound
  -- Shrink every radius by the same factor. Monotonicity bounds all samples by f x.
  let b := min 1 (min (ε/2) (m/(2*(K*L))))
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := min_le_left _ _
  have hbe : b < ε := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hbm : b ≤ m/(2*(K*L)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨(m/(2*K))*b^N, by positivity, ?_⟩
  intro x hx
  by_cases h0 : x = 0
  · simp [h0,hz,zero_pow hN.ne']
  have hxpos := norm_pos_iff.mpr h0
  let u := ‖x‖⁻¹ • x
  let r := b * ‖x‖
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,hxpos.ne']
  have hux : ‖x‖ • u = x := by simp [u,smul_smul,hxpos.ne']
  have hr : 0 ≤ r := mul_nonneg hb.le hxpos.le
  have hrx : r ≤ ‖x‖ := mul_le_of_le_one_left hxpos.le hb1
  have hrb : r ≤ b := mul_le_of_le_one_right hb.le (hx.trans hδ1.le)
  have hr1 := hrb.trans hb1
  have hs := samples (fun k => jet p k u) (f x + L*r^(N+1)) r hr hr1 (by
    intro t ht
    have htr : 0 ≤ t*r := mul_nonneg ht.1 hr
    have htrr : t*r ≤ r := mul_le_of_le_one_left hr ht.2
    have normtr : ‖(t*r) • u‖ = t*r := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg htr,hu,mul_one]
    have hrem := approx (y := (t*r) • u) (by
      rw [dist_zero_right,normtr]; exact (htrr.trans hrb).trans_lt hbe)
    have sum_eq : p.partialSum (N+1) ((t*r) • u) =
        ∑ k ∈ range (N+1), jet p k u * (t*r)^k := by
      apply sum_congr rfl
      intro k _
      exact (jet_scale p k (t*r) u).trans (mul_comm _ _)
    simp only [zero_add,Real.norm_eq_abs,normtr,abs_of_nonneg (pow_nonneg htr _),sum_eq] at hrem
    have htδ : t*r ∈ Set.Icc 0 δ := ⟨htr,(htrr.trans hrx).trans hx⟩
    have hlow := (hm u hu).monotoneOn (show (0:ℝ) ∈ Set.Icc 0 δ from ⟨le_rfl,hδ.le⟩) htδ htr
    have hhigh := (hm u hu).monotoneOn htδ (show ‖x‖ ∈ Set.Icc 0 δ from ⟨hxpos.le,hx⟩) (htrr.trans hrx)
    simp only [zero_smul,hz] at hlow
    simp only [hux] at hhigh
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htr htrr (N+1)) hL.le
    obtain ⟨hleft,hright⟩ := abs_le.mp hrem
    apply abs_le.mpr
    constructor <;> linarith)
  have hsmall : K*L*r ≤ m/2 := by
    have h := (le_div_iff₀ (show 0 < 2*(K*L) by positivity)).mp (hrb.trans hbm)
    linarith
  have hbound := RadialLowerBound.absorb_remainder hr hK hsmall
    ((mul_le_mul_of_nonneg_right (hgap u hu) (pow_nonneg hr N)).trans hs)
  simpa [r,mul_pow,mul_assoc] using hbound

end RadialProof

open RadialProof in
theorem OMA.solution : type_of% @OMA.S_mo_470988.main := by
  intro δ f hδ hδ1 ha hz hm
  have hat : AnalyticAt ℝ f (0 : E) := ha 0 (by simp [hδ.le])
  obtain ⟨p,hp⟩ := hat
  obtain ⟨N,hN,orders⟩ := finite_order hδ hp hz hm
  obtain ⟨c,hc,hall⟩ := fixed_order hδ hδ1 hp hz hm hN orders
  exact ⟨⟨N,c,hN,hc,hall⟩,fun q M hq hM hs => fixed_order hδ hδ1 hq hz hm hM hs⟩
