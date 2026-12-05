module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Yu, Shuqiang Zhu, "Two Colored
   Diagrams for Central Configurations of the Planar Five-vortex Problem", arXiv:2411.09715,
   https://arxiv.org/abs/2411.09715. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09715.SubdiagramConstraints

/-!
# Polygon and Multi-Cluster Sub-Diagram Constraints (Propositions 4.7–4.10)

This module formalizes the second half of Section 4 (`\label{sec:moreproperty}`, lines 637–755) of
Xiang Yu and Shuqiang Zhu, *Two Colored Diagrams for Central Configurations of the Planar
Five-vortex Problem* (`arXiv:2411.09715`), together with the two-circle isolated $z$-triangle
non-cancellation lemma used in Section 5:

* **Proposition 4.7** (`\label{Prp:triangle}`, lines 637–660): an isolated $z$-component forming a
  fully $z$- and $w$-stroked, $z$- and $w$-circled triangle `{u, v, w}` cannot satisfy $1 \prec
  z_{ku}$ for all $k \notin \{u, v, w\}$ (hence admits $k \notin \{u, v, w\}$ and a singular
  subsequence with $z_{ku} \preceq 1$, and is impossible whenever every external vertex is not
  $z$-close to `u`).
* **Proposition 4.8** (`\label{Prp:triangle2}`, lines 665–679): an isolated $z$-triangle of
  $z$-circled vertices `{u, v, w}` with $z_u \sim z_v \sim z_w$ satisfies $z_{ku} \prec
  \epsilon^{-2}$ for some $k \notin \{u, v, w\}$.
* **Proposition 4.9** (`\label{Prp:dumbbell}`, lines 692–719): two disjoint $z$-isolated
  $zw$-edges `{u, v}` and `{p, q}` of $z$- and $w$-circled vertices cannot have all external
  distances $z_{ku}, w_{ku}, z_{kp}, w_{kp}$ strictly dominating $1$; in particular, for $N = 5$
  such a configuration is unconditionally impossible (`prp_dumbbell_five_false`).
* **Proposition 4.10** (`\label{Prp:quadrilateral}`, lines 722–755): a $w$-isolated fully $z$- and
  $w$-stroked, fully $w$-circled quadrilateral `{u, v, p, q}` cannot satisfy $1 \prec w_{ku}$ for
  all $k \notin \{u, v, p, q\}$, proved cleanly via the subset virial identity without external
  Gröbner-basis software.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_09715

open Filter Topology
open scoped BigOperators ComplexConjugate

/-! ### Asymptotic helper lemmas for reciprocal differences and subsequence bounds -/

/-- If `¬ AsympPrec constOneSeq f` ($\neg (1 \prec f)$), then along a strictly increasing
subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ we have $f \circ \varphi \preceq 1$. -/
theorem exists_subseq_asympPrecEq_constOne_of_not_asympPrec {f : ℕ → ℂ}
    (hnot : ¬ AsympPrec constOneSeq f) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ AsympPrecEq (fun n ↦ f (φ n)) constOneSeq := by
  rw [AsympPrec_def, Metric.tendsto_nhds] at hnot
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, ∃ n : ℕ, m < n ∧ δ ≤ ‖constOneSeq n / f n‖ := by
    by_contra hall
    apply hnot
    intro δ hδ
    rw [eventually_atTop]
    by_contra hnot_ev
    have hm : ∀ m : ℕ, ∃ n : ℕ, m < n ∧ δ ≤ ‖constOneSeq n / f n‖ := by
      intro m
      by_contra hno
      apply hnot_ev
      refine ⟨m + 1, fun n hn ↦ ?_⟩
      by_contra hge
      have hle : δ ≤ ‖constOneSeq n / f n‖ := by
        rw [dist_zero_right] at hge; linarith
      exact hno ⟨n, by omega, hle⟩
    exact hall ⟨δ, hδ, hm⟩
  obtain ⟨δ, hδ, hex⟩ := hex_δ
  choose nxt hnxt_gt hnxt_ge using hex
  let n₀ := nxt 0
  let φ : ℕ → ℕ := fun k ↦ Nat.rec n₀ (fun _ prev ↦ nxt prev) k
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnxt_gt (φ k)
  have hmem : ∀ k : ℕ, δ ≤ ‖constOneSeq (φ k) / f (φ k)‖ := by
    intro k
    cases k with
    | zero => exact hnxt_ge 0
    | succ j => exact hnxt_ge (φ j)
  refine ⟨φ, hφ, δ⁻¹, inv_nonneg.mpr hδ.le, Eventually.of_forall fun k ↦ ?_⟩
  have hk := hmem k
  rw [constOneSeq_apply, norm_div, norm_one] at hk
  dsimp only
  rw [constOneSeq_apply, norm_one, mul_one]
  by_cases hf0 : f (φ k) = 0
  · rw [hf0, norm_zero, div_zero] at hk; linarith
  · have hpos : 0 < ‖f (φ k)‖ := norm_pos_iff.mpr hf0
    have hmul : δ * ‖f (φ k)‖ ≤ 1 := (le_div_iff₀ hpos).mp hk
    have hstep : δ⁻¹ * (δ * ‖f (φ k)‖) ≤ δ⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ.le)
    have hlhs : δ⁻¹ * (δ * ‖f (φ k)‖) = ‖f (φ k)‖ := by field_simp [hδ.ne']
    linarith

/-- Any non-$z$-close pair $(m, u)$ satisfies $z_{mu} \approx \epsilon^{-2}$, and hence
$1 \prec z_{mu}$. -/
theorem SingularSequence.constOne_asympPrec_zDiff_of_not_isZClose {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {m u : Fin N} (hnot : ¬ S.IsZClose m u) :
    AsympPrec constOneSeq (fun n ↦ (S.seq n).zDiff m u) := by
  obtain ⟨_, ⟨Cz, hCz0, hCz⟩⟩ := (S.not_isZClose_iff_asympApprox_zDiff m u).mp hnot
  rw [AsympPrec_def, Metric.tendsto_nhds]
  intro δ hδ
  have h0 : Tendsto (fun n ↦ Cz * ((S.seq n).normZ)⁻¹) atTop (nhds 0) := by
    simpa using S.tendsto_epsSq_zero.const_mul Cz
  filter_upwards [hCz, h0.eventually (gt_mem_nhds hδ)] with n hzn hn
  rw [S.norm_invEpsSq n] at hzn
  rw [dist_zero_right, constOneSeq_apply, norm_div, norm_one]
  have hposZ : 0 < (S.seq n).normZ := S.normZ_pos n
  have hCz_pos : 0 < Cz := by
    by_contra hle
    have hCz_eq : Cz = 0 := le_antisymm (le_of_not_gt hle) hCz0
    rw [hCz_eq, zero_mul] at hzn
    linarith
  have hf_pos : 0 < ‖(S.seq n).zDiff m u‖ := by
    by_contra hle
    have hf0 : ‖(S.seq n).zDiff m u‖ = 0 := le_antisymm (le_of_not_gt hle) (norm_nonneg _)
    rw [hf0, mul_zero] at hzn
    linarith
  have hbound : 1 / ‖(S.seq n).zDiff m u‖ ≤ Cz * ((S.seq n).normZ)⁻¹ := by
    rw [div_le_iff₀ hf_pos]
    have hstep : 1 * (S.seq n).normZ ≤ (Cz * ((S.seq n).normZ)⁻¹ * ‖(S.seq n).zDiff m u‖) *
        (S.seq n).normZ := by
      have hr : (Cz * ((S.seq n).normZ)⁻¹ * ‖(S.seq n).zDiff m u‖) * (S.seq n).normZ =
          Cz * ‖(S.seq n).zDiff m u‖ := by field_simp [hposZ.ne']
      rw [one_mul, hr]; exact hzn
    exact le_of_mul_le_mul_right hstep hposZ
  exact lt_of_le_of_lt hbound hn

/-- Along a singular sequence `S`, `Tendsto S.epsSq atTop (nhds 0)`. -/
theorem SingularSequence.tendsto_epsSq_nhds_zero {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) : Tendsto S.epsSq atTop (nhds 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp S.tendsto_epsSq_zero
  exact h.congr fun n ↦ by simp [Function.comp_apply, SingularSequence.epsSq_apply]

/-- If $w$-stroke $(u, k)$ holds (or $u = k$), then $(z_{uk} / \epsilon^2)$ converges. -/
theorem SingularSequence.tendsto_zDiff_div_epsSq_of_eq_or_wStroke {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {u k : Fin N}
    (huk : u = k ∨ S.diagram.wStroke u k = true) :
    Tendsto (fun n ↦ (S.seq n).zDiff u k / S.epsSq n) atTop
      (nhds (if u = k then 0 else (S.WLim u k)⁻¹)) := by
  by_cases heq : u = k
  · subst heq
    simp only [↓reduceIte, ExtendedConfig.zDiff_apply, sub_self, zero_div]
    exact tendsto_const_nhds
  · simp only [heq, ↓reduceIte]
    have hw : S.diagram.wStroke u k = true := huk.resolve_left heq
    have hW_ne : S.WLim u k ≠ 0 := by simpa using hw
    refine ((S.tendsto_scaled_W u k).inv₀ hW_ne).congr fun n ↦ ?_
    have hmul := (S.sol n).mul_zDiff_of_ne heq
    have hz := eq_inv_of_mul_eq_one_right hmul
    simp only [SingularSequence.invEpsSq_apply, SingularSequence.epsSq_apply,
      Complex.ofReal_inv, hz]
    field_simp [S.invEpsSq_ne_zero n, left_ne_zero_of_mul_eq_one hmul]

/-- Dual: if $z$-stroke $(u, k)$ holds (or $u = k$), then $(w_{uk} / \epsilon^2)$ converges. -/
theorem SingularSequence.tendsto_wDiff_div_epsSq_of_eq_or_zStroke {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {u k : Fin N}
    (huk : u = k ∨ S.diagram.zStroke u k = true) :
    Tendsto (fun n ↦ (S.seq n).wDiff u k / S.epsSq n) atTop
      (nhds (if u = k then 0 else (S.ZLim u k)⁻¹)) := by
  refine (S.swapZW.tendsto_zDiff_div_epsSq_of_eq_or_wStroke huk).congr fun n ↦ ?_
  change (S.seq n).wDiff u k / (((S.seq n).normW)⁻¹ : ℝ) =
    (S.seq n).wDiff u k / (((S.seq n).normZ)⁻¹ : ℝ)
  rw [S.normZ_eq_normW n]

/-- Key external-perturbation cancellation: if $m \neq u$, $m \neq k$, $1 \prec z_{mu}$, and either
$u = k$ or $(u, k)$ is a $w$-stroke ($z_{uk} \approx \epsilon^2$), then
$(W_{mk} - W_{mu}) / \epsilon^2 \to 0$. -/
theorem SingularSequence.tendsto_W_sub_div_epsSq_zero {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {m u k : Fin N} (hmu : m ≠ u) (hmk : m ≠ k)
    (hprec : AsympPrec constOneSeq (fun n ↦ (S.seq n).zDiff m u))
    (huk : u = k ∨ S.diagram.wStroke u k = true) :
    Tendsto (fun n ↦ ((S.seq n).W m k - (S.seq n).W m u) / S.epsSq n) atTop (nhds 0) := by
  by_cases heq : u = k
  · subst heq; simp
  · have hz_scaled := S.tendsto_zDiff_div_epsSq_of_eq_or_wStroke huk
    simp only [heq, ↓reduceIte] at hz_scaled
    have hz_zero : Tendsto (fun n ↦ (S.seq n).zDiff u k) atTop (nhds 0) := by
      have hprod := hz_scaled.mul S.tendsto_epsSq_nhds_zero
      rw [mul_zero] at hprod
      exact hprod.congr fun n ↦ div_mul_cancel₀ _ (S.epsSq_ne_zero n)
    have hinv_mu : Tendsto (fun n ↦ 1 / (S.seq n).zDiff m u) atTop (nhds 0) := by
      simpa [AsympPrec_def] using hprec
    have hden : Tendsto (fun n ↦ 1 + (S.seq n).zDiff u k * (1 / (S.seq n).zDiff m u))
        atTop (nhds 1) := by
      simpa using (hz_zero.mul hinv_mu).const_add 1
    have hinv_mk : Tendsto (fun n ↦ 1 / (S.seq n).zDiff m k) atTop (nhds 0) := by
      have hq := hinv_mu.div hden one_ne_zero
      rw [zero_div] at hq
      refine hq.congr fun n ↦ ?_
      dsimp only [Pi.div_apply]
      have hd_mu : (S.seq n).zDiff m u ≠ 0 :=
        sub_ne_zero.mpr ((S.sol n).isCollisionFree_z hmu).symm
      have hd_mk : (S.seq n).zDiff m k ≠ 0 :=
        sub_ne_zero.mpr ((S.sol n).isCollisionFree_z hmk).symm
      have hcoc : (S.seq n).zDiff m u + (S.seq n).zDiff u k = (S.seq n).zDiff m k := by
        simp [ExtendedConfig.zDiff_apply]
      have hden_eq : 1 + (S.seq n).zDiff u k * (1 / (S.seq n).zDiff m u) =
          (S.seq n).zDiff m k / (S.seq n).zDiff m u := by
        rw [← hcoc]; field_simp [hd_mu]
      rw [hden_eq]
      field_simp [hd_mu, hd_mk]
    have hprod3 := ((hz_scaled.neg.mul hinv_mk).mul hinv_mu)
    simp only [mul_zero] at hprod3
    refine hprod3.congr fun n ↦ ?_
    have hWk := eq_one_div_of_mul_eq_one_left ((S.sol n).mul_zDiff_of_ne hmk)
    have hWu := eq_one_div_of_mul_eq_one_left ((S.sol n).mul_zDiff_of_ne hmu)
    have hd_mu : (S.seq n).zDiff m u ≠ 0 :=
      sub_ne_zero.mpr ((S.sol n).isCollisionFree_z hmu).symm
    have hd_mk : (S.seq n).zDiff m k ≠ 0 :=
      sub_ne_zero.mpr ((S.sol n).isCollisionFree_z hmk).symm
    have heps_ne : S.epsSq n ≠ 0 := S.epsSq_ne_zero n
    have hcoc : (S.seq n).zDiff m u - (S.seq n).zDiff m k = -(S.seq n).zDiff u k := by
      simp [ExtendedConfig.zDiff_apply]
    rw [hWk, hWu]
    field_simp [hd_mu, hd_mk, heps_ne]
    linear_combination hcoc.symm

/-! ### Master Theorem for Propositions 4.7 and 4.10 -/

/-- Coordinate-free virial theorem unifying **Proposition 4.7** (`|K| = 3`) and **Proposition 4.10**
(`|K| = 4`, via `swapZW`): if $K \subseteq \mathrm{Fin}\,N$ ($i_0 \in K$) is isolated in the
$z$-diagram, fully $z$- and $w$-stroked, and fully $z$-circled, then it is impossible that
$1 \prec z_{m i_0}$ for all $m \notin K$. -/
theorem SingularSequence.not_forall_constOne_prec_of_isolated_fullyStroked
    {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ} (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0)
    {K : Finset (Fin N)} {i₀ : Fin N} (hi₀ : i₀ ∈ K)
    (hisoZ : S.diagram.IsIsolatedZComponent K)
    (hfullZ : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → S.diagram.zStroke i j = true)
    (hfullW : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → S.diagram.wStroke i j = true)
    (hcircZ : ∀ k ∈ K, S.diagram.zCircle k = true) :
    ¬ (∀ m : Fin N, m ∉ K → AsympPrec constOneSeq (fun n ↦ (S.seq n).zDiff m i₀)) := by
  intro hall
  have hKne : K.Nonempty := ⟨i₀, hi₀⟩
  -- Step 1: Rule IV on K gives subsetVorticity Γ K = 0
  have hK_filt : K.filter (fun k ↦ S.diagram.zCircle k = true) = K :=
    Finset.filter_true_of_mem fun k hk ↦ hcircZ k hk
  have hcloseZ : ∀ k ∈ K, ∀ l ∈ K, S.IsZClose k l := fun k hk l hl ↦ by
    by_cases hkl : k = l
    · subst hkl; rw [S.isZClose_iff_zLim_eq]
    · exact S.isZClose_of_wStroke (hfullW k hk l hl hkl)
  have hvK : subsetVorticity Γ K = 0 := by
    have hrule4 := (S.rule_IV hΓ hisoZ).2
    rw [hK_filt] at hrule4
    exact hrule4 hKne hcloseZ
  -- Step 2: (∑_{k ∈ K} Γ_k w_{i₀ k}) / ε² → 0
  have hw_sum_lim : Tendsto (fun n ↦ (∑ k ∈ K, (Γ k : ℂ) * (S.seq n).wDiff i₀ k) / S.epsSq n)
      atTop (nhds 0) := by
    have hconj_lim : Tendsto
        (fun n ↦ (conj Λ * ∑ k ∈ K, (Γ k : ℂ) * (S.seq n).w k) / S.epsSq n) atTop (nhds 0) := by
      have hext_m : ∀ m ∈ Finset.univ \ K,
          Tendsto (fun n ↦ ∑ k ∈ K, (Γ k : ℂ) * (Γ m : ℂ) *
              (((S.seq n).W m k - (S.seq n).W m i₀) / S.epsSq n))
            atTop (nhds 0) := by
        intro m hm
        have hm_not : m ∉ K := (Finset.mem_sdiff.mp hm).2
        have hmi₀ : m ≠ i₀ := fun h ↦ hm_not (h ▸ hi₀)
        have h0 : (0 : ℂ) = ∑ k ∈ K, (0 : ℂ) := by simp
        rw [h0]
        refine tendsto_finset_sum_complex K fun k hk ↦ ?_
        have hmk : m ≠ k := fun h ↦ hm_not (h ▸ hk)
        have huk : i₀ = k ∨ S.diagram.wStroke i₀ k = true :=
          if hik : i₀ = k then Or.inl hik else Or.inr (hfullW i₀ hi₀ k hk hik)
        simpa using (S.tendsto_W_sub_div_epsSq_zero hmi₀ hmk (hall m hm_not) huk).const_mul
          ((Γ k : ℂ) * (Γ m : ℂ))
      have hsum0 : Tendsto (fun n ↦ ∑ m ∈ Finset.univ \ K, ∑ k ∈ K,
            (Γ k : ℂ) * (Γ m : ℂ) * (((S.seq n).W m k - (S.seq n).W m i₀) / S.epsSq n))
          atTop (nhds 0) := by
        have h0 : (0 : ℂ) = ∑ m ∈ Finset.univ \ K, (0 : ℂ) := by simp
        rw [h0]
        exact tendsto_finset_sum_complex _ hext_m
      refine hsum0.congr fun n ↦ ?_
      symm
      rw [(S.sol n).conj_lambda_mul_sum_w_subset K, Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hvanish : ∑ k ∈ K, (Γ k : ℂ) * (Γ m : ℂ) * (S.seq n).W m i₀ = 0 := by
        have h : ∑ k ∈ K, (Γ k : ℂ) * (Γ m : ℂ) * (S.seq n).W m i₀ =
            (subsetVorticity Γ K : ℂ) * ((Γ m : ℂ) * (S.seq n).W m i₀) := by
          rw [subsetVorticity_apply, Complex.ofReal_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
        rw [h, hvK, Complex.ofReal_zero, zero_mul]
      rw [← sub_zero (∑ k ∈ K, (Γ k : ℂ) * (Γ m : ℂ) * (S.seq n).W m k), ← hvanish,
        ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_sub, mul_div_assoc]
    have hconj_ne : conj Λ ≠ 0 := star_ne_zero.mpr (S.sol 0).lambda_ne_zero
    have hw0 := hconj_lim.const_mul (conj Λ)⁻¹
    rw [mul_zero] at hw0
    refine hw0.congr fun n ↦ ?_
    have hdiff_eq : ∑ k ∈ K, (Γ k : ℂ) * (S.seq n).wDiff i₀ k =
        ∑ k ∈ K, (Γ k : ℂ) * (S.seq n).w k := by
      have h1 : ∑ k ∈ K, (Γ k : ℂ) * (S.seq n).wDiff i₀ k =
          (∑ k ∈ K, (Γ k : ℂ) * (S.seq n).w k) -
            (subsetVorticity Γ K : ℂ) * (S.seq n).w i₀ := by
        rw [subsetVorticity_apply, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [ExtendedConfig.wDiff_apply, mul_sub]
      rw [h1, hvK, Complex.ofReal_zero, zero_mul, sub_zero]
    rw [hdiff_eq]
    field_simp [hconj_ne, S.epsSq_ne_zero n]
  -- Step 3: Take limit of (S.sol n).lambda_mul_sum_z_wDiff_subset K i₀ to get L_K = 0
  have hlhs0 : Tendsto (fun n ↦ Λ * ∑ k ∈ K, (Γ k : ℂ) * (S.seq n).z k * (S.seq n).wDiff i₀ k)
      atTop (nhds 0) := by
    have hpart1 : Tendsto (fun n ↦ ((S.seq n).z i₀ / S.invEpsSq n) *
          ((∑ k ∈ K, (Γ k : ℂ) * (S.seq n).wDiff i₀ k) / S.epsSq n))
        atTop (nhds 0) := by
      simpa using (S.tendsto_scaled_z i₀).mul hw_sum_lim
    have hpart2 : Tendsto (fun n ↦ ∑ k ∈ K,
          (Γ k : ℂ) * (S.seq n).zDiff i₀ k * (S.seq n).wDiff i₀ k)
        atTop (nhds 0) := by
      have h0 : (0 : ℂ) = ∑ k ∈ K, (0 : ℂ) := by simp
      rw [h0]
      refine tendsto_finset_sum_complex K fun k hk ↦ ?_
      have hukW : i₀ = k ∨ S.diagram.wStroke i₀ k = true :=
        if hik : i₀ = k then Or.inl hik else Or.inr (hfullW i₀ hi₀ k hk hik)
      have hukZ : i₀ = k ∨ S.diagram.zStroke i₀ k = true :=
        if hik : i₀ = k then Or.inl hik else Or.inr (hfullZ i₀ hi₀ k hk hik)
      have hz_lim := S.tendsto_zDiff_div_epsSq_of_eq_or_wStroke hukW
      have hw_lim := S.tendsto_wDiff_div_epsSq_of_eq_or_zStroke hukZ
      have hprod := (((hz_lim.mul hw_lim).mul (S.tendsto_epsSq_nhds_zero.pow 2))).const_mul
        (Γ k : ℂ)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hprod
      refine hprod.congr fun n ↦ ?_
      field_simp [S.epsSq_ne_zero n]
    have hcomb := (hpart1.add hpart2).const_mul Λ
    simp only [add_zero, mul_zero] at hcomb
    refine hcomb.congr fun n ↦ ?_
    congr 1
    have hprod_eps : S.invEpsSq n * S.epsSq n = 1 := by
      simp only [SingularSequence.invEpsSq_apply, SingularSequence.epsSq_apply, Complex.ofReal_inv]
      exact mul_inv_cancel₀ (S.invEpsSq_ne_zero n)
    have hfirst : ((S.seq n).z i₀ / S.invEpsSq n) *
          ((∑ k ∈ K, (Γ k : ℂ) * (S.seq n).wDiff i₀ k) / S.epsSq n) =
        (S.seq n).z i₀ * ∑ k ∈ K, (Γ k : ℂ) * (S.seq n).wDiff i₀ k := by
      rw [div_mul_div_comm, hprod_eps, div_one]
    rw [hfirst, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ExtendedConfig.zDiff_apply]
    ring
  have hrhsL : Tendsto (fun n ↦ Λ * ∑ k ∈ K, (Γ k : ℂ) * (S.seq n).z k * (S.seq n).wDiff i₀ k)
      atTop (nhds (subsetAngularMomentum Γ K : ℂ)) := by
    have hext0 : Tendsto (fun n ↦ ∑ k ∈ K, ∑ m ∈ Finset.univ \ K,
          (Γ k : ℂ) * (Γ m : ℂ) * (S.seq n).Z m k * (S.seq n).wDiff i₀ k)
        atTop (nhds 0) := by
      have h0 : (0 : ℂ) = ∑ k ∈ K, ∑ m ∈ Finset.univ \ K, (0 : ℂ) := by simp
      rw [h0]
      refine tendsto_finset_sum_complex K fun k hk ↦ tendsto_finset_sum_complex _ fun m hm ↦ ?_
      have hm_not : m ∉ K := (Finset.mem_sdiff.mp hm).2
      have hst_false : S.diagram.zStroke m k = false :=
        S.diagram.zStroke_symm k m ▸ hisoZ k hk m hm_not
      have hZ0 : S.ZLim m k = 0 := by simpa using hst_false
      have hZ_lim : Tendsto (fun n ↦ (S.seq n).Z m k / S.invEpsSq n) atTop (nhds 0) := by
        simpa [hZ0] using S.tendsto_scaled_Z m k
      have hukZ : i₀ = k ∨ S.diagram.zStroke i₀ k = true :=
        if hik : i₀ = k then Or.inl hik else Or.inr (hfullZ i₀ hi₀ k hk hik)
      have hw_lim := S.tendsto_wDiff_div_epsSq_of_eq_or_zStroke hukZ
      have hprod := (hZ_lim.mul hw_lim).const_mul ((Γ k : ℂ) * (Γ m : ℂ))
      simp only [ zero_mul, mul_zero] at hprod
      refine hprod.congr fun n ↦ ?_
      have hprod_eps : S.invEpsSq n * S.epsSq n = 1 := by
        simp only [SingularSequence.invEpsSq_apply, SingularSequence.epsSq_apply,
          Complex.ofReal_inv]
        exact mul_inv_cancel₀ (S.invEpsSq_ne_zero n)
      rw [div_mul_div_comm, hprod_eps, div_one]; ring
    have h := hext0.const_add (subsetAngularMomentum Γ K : ℂ)
    rw [add_zero] at h
    exact h.congr fun n ↦ ((S.sol n).lambda_mul_sum_z_wDiff_subset K i₀).symm
  have hLK : subsetAngularMomentum Γ K = 0 :=
    Complex.ofReal_eq_zero.mp (tendsto_nhds_unique hrhsL hlhs0)
  exact not_subsetVorticity_eq_zero_and_subsetAngularMomentum_eq_zero hKne
    (fun j _ ↦ hΓ j) ⟨hvK, hLK⟩

/-! ### Proposition 4.7 -/

/-- **Proposition 4.7** (`\label{Prp:triangle}`, lines 637–660): Assume a triangle with distinct
vertices `u, v, w` is fully $z$- and $w$-stroked, fully $z$- and $w$-circled, and isolated in the
$z$-diagram. Then there exists $k \notin \{u, v, w\}$ with $\neg (1 \prec z_{ku})$, and hence a
strictly increasing subsequence along which $z_{ku} \preceq 1$. -/
theorem SingularSequence.prp_triangle {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0)
    {u v w : Fin N} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hzw_uv : S.diagram.isZWEdge u v = true)
    (hzw_uw : S.diagram.isZWEdge u w = true)
    (hzw_vw : S.diagram.isZWEdge v w = true)
    (hcu : S.diagram.zCircle u = true) (hcv : S.diagram.zCircle v = true)
    (hcw : S.diagram.zCircle w = true)
    (_hwu : S.diagram.wCircle u = true) (_hwv : S.diagram.wCircle v = true)
    (_hww : S.diagram.wCircle w = true)
    (hisoZ : S.diagram.IsIsolatedZComponent ({u, v, w} : Finset (Fin N))) :
    (∃ k : Fin N, k ∉ ({u, v, w} : Finset (Fin N)) ∧
      ¬ AsympPrec constOneSeq (fun n ↦ (S.seq n).zDiff k u)) ∧
    (∃ (k : Fin N) (φ : ℕ → ℕ), StrictMono φ ∧ k ∉ ({u, v, w} : Finset (Fin N)) ∧
      AsympPrecEq (fun n ↦ (S.seq (φ n)).zDiff k u) constOneSeq) := by
  let K : Finset (Fin N) := {u, v, w}
  have hzw_pairs : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → S.diagram.isZWEdge i j = true := by
    intro i hi j hj hij
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hi hj
    have hsym : ∀ a b, S.diagram.isZWEdge a b = S.diagram.isZWEdge b a := fun a b ↦ by
      rw [TwoColoredDiagram.isZWEdge_apply, TwoColoredDiagram.isZWEdge_apply,
        S.diagram.zStroke_symm a b, S.diagram.wStroke_symm a b]
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact hzw_uv
    · exact hzw_uw
    · exact (hsym _ _).trans hzw_uv
    · exact absurd rfl hij
    · exact hzw_vw
    · exact (hsym _ _).trans hzw_uw
    · exact (hsym _ _).trans hzw_vw
    · exact absurd rfl hij
  have hnot_all := S.not_forall_constOne_prec_of_isolated_fullyStroked hΓ
    (show u ∈ K by simp [K]) hisoZ
    (fun i hi j hj hij ↦ (Bool.and_eq_true_iff.mp (hzw_pairs i hi j hj hij)).1)
    (fun i hi j hj hij ↦ (Bool.and_eq_true_iff.mp (hzw_pairs i hi j hj hij)).2)
    (fun k hk ↦ by
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> assumption)
  have hex : ∃ k : Fin N, k ∉ K ∧ ¬ AsympPrec constOneSeq (fun n ↦ (S.seq n).zDiff k u) := by
    by_contra hno
    exact hnot_all fun k hk ↦ by_contra fun hn ↦ hno ⟨k, hk, hn⟩
  obtain ⟨k, hk, hnot_k⟩ := hex
  obtain ⟨φ, hφ, hprecEq⟩ := exists_subseq_asympPrecEq_constOne_of_not_asympPrec hnot_k
  exact ⟨⟨k, hk, hnot_k⟩, ⟨k, φ, hφ, hk, hprecEq⟩⟩

/-- Diagram-level exclusion corollary of **Proposition 4.7** (used in Section 5.4.1 to exclude the
second and fourth diagrams of Figure 5): if a triangle `{u, v, w}` satisfies Proposition 4.7 and no
external vertex $k \notin \{u, v, w\}$ is $z$-circled, we get an immediate contradiction. -/
theorem SingularSequence.prp_triangle_uncircled_rest_false {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0)
    {u v w : Fin N} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hzw_uv : S.diagram.isZWEdge u v = true)
    (hzw_uw : S.diagram.isZWEdge u w = true)
    (hzw_vw : S.diagram.isZWEdge v w = true)
    (hcu : S.diagram.zCircle u = true) (hcv : S.diagram.zCircle v = true)
    (hcw : S.diagram.zCircle w = true)
    (hwu : S.diagram.wCircle u = true) (hwv : S.diagram.wCircle v = true)
    (hww : S.diagram.wCircle w = true)
    (hisoZ : S.diagram.IsIsolatedZComponent ({u, v, w} : Finset (Fin N)))
    (huncirc : ∀ k : Fin N, k ∉ ({u, v, w} : Finset (Fin N)) → S.diagram.zCircle k = false) :
    False := by
  obtain ⟨⟨k, hk, hnot_prec⟩, _⟩ :=
    S.prp_triangle hΓ huv huw hvw hzw_uv hzw_uw hzw_vw hcu hcv hcw hwu hwv hww hisoZ
  have hnot_cl : ¬ S.IsZClose k u := by
    intro hcl
    have heq := S.rule_II hcl
    rw [huncirc k hk, hcu] at heq
    exact Bool.noConfusion heq
  exact hnot_prec (S.constOne_asympPrec_zDiff_of_not_isZClose hnot_cl)

/-! ### Proposition 4.8 -/

/-- Asymptotic equivalence $z_u \sim z_v$ for a $z$-circled vertex $u$ is equivalent to
$z$-closeness `S.IsZClose u v`. -/
theorem SingularSequence.asympSim_z_iff_isZClose {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {u v : Fin N} (hcu : S.diagram.zCircle u = true) :
    AsympSim (fun n ↦ (S.seq n).z u) (fun n ↦ (S.seq n).z v) ↔ S.IsZClose u v := by
  have hzu_ne : S.zLim u ≠ 0 := by simpa using hcu
  rw [S.isZClose_iff_zLim_eq, AsympSim_def]
  constructor
  · intro hsim
    have hprod := hsim.mul (S.tendsto_scaled_z v)
    rw [one_mul] at hprod
    have hcongr : Tendsto (fun n ↦ (S.seq n).z u / S.invEpsSq n) atTop (nhds (S.zLim v)) := by
      refine Tendsto.congr' ?_ hprod
      have hzv_ev : ∀ᶠ n in atTop, (S.seq n).z v ≠ 0 := by
        have h1 : ∀ᶠ n in atTop, ((S.seq n).z u / (S.seq n).z v) ≠ 0 :=
          hsim.eventually_ne one_ne_zero
        filter_upwards [h1] with n hn hv0
        rw [hv0, div_zero] at hn; exact hn rfl
      filter_upwards [hzv_ev] with n hzv
      field_simp [hzv, S.invEpsSq_ne_zero n]
    exact tendsto_nhds_unique (S.tendsto_scaled_z u) hcongr
  · intro heq
    have hzv_ne : S.zLim v ≠ 0 := heq ▸ hzu_ne
    have hquot := (S.tendsto_scaled_z u).div (S.tendsto_scaled_z v) hzv_ne
    rw [heq, div_self hzv_ne] at hquot
    exact hquot.congr fun n ↦ div_div_div_cancel_right₀ (S.invEpsSq_ne_zero n) _ _

/-- **Proposition 4.8** (`\label{Prp:triangle2}`, lines 665–679): Suppose a diagram has an isolated
triangle of $z$-strokes `{u, v, w}` in the $z$-diagram, where `u, v, w` are all $z$-circled and
$z_u \sim z_v \sim z_w$. Then there exists $k \notin \{u, v, w\}$ such that
$z_{ku} \prec \epsilon^{-2}$. -/
theorem SingularSequence.prp_triangle2 {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0)
    {u v w : Fin N} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hst_uv : S.diagram.zStroke u v = true)
    (hst_uw : S.diagram.zStroke u w = true)
    (hst_vw : S.diagram.zStroke v w = true)
    (hcu : S.diagram.zCircle u = true)
    (hcv : S.diagram.zCircle v = true)
    (hcw : S.diagram.zCircle w = true)
    (hisoZ : S.diagram.IsIsolatedZComponent ({u, v, w} : Finset (Fin N)))
    (hsim_uv : AsympSim (fun n ↦ (S.seq n).z u) (fun n ↦ (S.seq n).z v))
    (hsim_uw : AsympSim (fun n ↦ (S.seq n).z u) (fun n ↦ (S.seq n).z w)) :
    ∃ k : Fin N, k ∉ ({u, v, w} : Finset (Fin N)) ∧
      AsympPrec (fun n ↦ (S.seq n).zDiff k u) S.invEpsSq := by
  by_contra hnone
  let K : Finset (Fin N) := {u, v, w}
  have hcl_uv : S.IsZClose u v := (S.asympSim_z_iff_isZClose hcu).mp hsim_uv
  have hcl_uw : S.IsZClose u w := (S.asympSim_z_iff_isZClose hcu).mp hsim_uw
  have hzu_eq_v : S.zLim u = S.zLim v := (S.isZClose_iff_zLim_eq u v).mp hcl_uv
  have hzu_eq_w : S.zLim u = S.zLim w := (S.isZClose_iff_zLim_eq u w).mp hcl_uw
  -- Rule IV on K gives Γ_u + Γ_v + Γ_w = 0:
  have hK_filt : K.filter (fun k ↦ S.diagram.zCircle k = true) = K :=
    Finset.filter_true_of_mem fun k hk ↦ by
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> assumption
  have hvK : subsetVorticity Γ K = 0 := by
    have hrule4 := (S.rule_IV hΓ hisoZ).2
    rw [hK_filt] at hrule4
    refine hrule4 ⟨u, by simp [K]⟩ fun i hi j hj ↦ ?_
    rw [S.isZClose_iff_zLim_eq]
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp [← hzu_eq_v, ← hzu_eq_w]
  have hsum_vort : Γ u + Γ v + Γ w = 0 := by
    have hu_not : u ∉ ({v, w} : Finset (Fin N)) := by simp [huv, huw]
    rw [show K = insert u {v, w} from rfl, subsetVorticity_apply, Finset.sum_insert hu_not,
      Finset.sum_pair hvw, ← add_assoc] at hvK
    exact hvK
  -- Every m ∉ K satisfies zLim u ≠ zLim m, so (W_{mj} - W_{mu}) / ε² → 0 for j ∈ K:
  have hW_diff_zero : ∀ m ∈ Finset.univ \ K, ∀ j ∈ K,
      Tendsto (fun n ↦ ((S.seq n).W m j - (S.seq n).W m u) / S.epsSq n) atTop (nhds 0) := by
    intro m hm j hj
    have hm_not : m ∉ K := (Finset.mem_sdiff.mp hm).2
    have hmu : m ≠ u := fun h ↦ hm_not (by simp [K, h])
    have hmj : m ≠ j := fun h ↦ hm_not (h ▸ hj)
    have hnot_cl : ¬ S.IsZClose m u := fun hcl ↦ hnone ⟨m, hm_not, hcl⟩
    have hz_mu_ne : S.zLim u - S.zLim m ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hnot_cl ((S.isZClose_iff_zLim_eq m u).mpr heq.symm)
    have hz_uj_eq : S.zLim j = S.zLim u := by
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> simp [← hzu_eq_v, ← hzu_eq_w]
    have hz_mj_ne : S.zLim j - S.zLim m ≠ 0 := hz_uj_eq ▸ hz_mu_ne
    have hlim_mu : Tendsto (fun n ↦ (S.seq n).zDiff m u / S.invEpsSq n)
        atTop (nhds (S.zLim u - S.zLim m)) := by
      simpa [ExtendedConfig.zDiff_apply, sub_div] using
        (S.tendsto_scaled_z u).sub (S.tendsto_scaled_z m)
    have hlim_mj : Tendsto (fun n ↦ (S.seq n).zDiff m j / S.invEpsSq n)
        atTop (nhds (S.zLim j - S.zLim m)) := by
      simpa [ExtendedConfig.zDiff_apply, sub_div] using
        (S.tendsto_scaled_z j).sub (S.tendsto_scaled_z m)
    have hlim_uj : Tendsto (fun n ↦ (S.seq n).zDiff u j / S.invEpsSq n) atTop (nhds 0) := by
      simpa [ExtendedConfig.zDiff_apply, sub_div, hz_uj_eq] using
        (S.tendsto_scaled_z j).sub (S.tendsto_scaled_z u)
    have hquot := hlim_uj.neg.div (hlim_mj.mul hlim_mu) (mul_ne_zero hz_mj_ne hz_mu_ne)
    rw [neg_zero, zero_div] at hquot
    refine hquot.congr fun n ↦ ?_
    dsimp only [Pi.div_apply]
    have hWj := eq_one_div_of_mul_eq_one_left ((S.sol n).mul_zDiff_of_ne hmj)
    have hWu := eq_one_div_of_mul_eq_one_left ((S.sol n).mul_zDiff_of_ne hmu)
    have hdj : (S.seq n).zDiff m j ≠ 0 := sub_ne_zero.mpr ((S.sol n).isCollisionFree_z hmj).symm
    have hdu : (S.seq n).zDiff m u ≠ 0 := sub_ne_zero.mpr ((S.sol n).isCollisionFree_z hmu).symm
    have hinv_ne : S.invEpsSq n ≠ 0 := S.invEpsSq_ne_zero n
    have heps_eq : S.epsSq n = 1 / S.invEpsSq n := by
      simp [SingularSequence.epsSq_apply, SingularSequence.invEpsSq_apply, one_div]
    rw [hWj, hWu, heps_eq]
    field_simp [hdj, hdu, hinv_ne]
    simp only [ExtendedConfig.zDiff_apply]
    ring
  -- Hence (∑_{j ∈ K} Γ_j w_j) / ε² → 0:
  have hw_sum0 : Tendsto (fun n ↦ (∑ j ∈ K, (Γ j : ℂ) * (S.seq n).w j) / S.epsSq n)
      atTop (nhds 0) := by
    have hconj0 : Tendsto
        (fun n ↦ (conj Λ * ∑ j ∈ K, (Γ j : ℂ) * (S.seq n).w j) / S.epsSq n) atTop (nhds 0) := by
      have h0 : (0 : ℂ) = ∑ m ∈ Finset.univ \ K, ∑ j ∈ K, (0 : ℂ) := by simp
      have hsum : Tendsto (fun n ↦ ∑ m ∈ Finset.univ \ K, ∑ j ∈ K,
            (Γ j : ℂ) * (Γ m : ℂ) * (((S.seq n).W m j - (S.seq n).W m u) / S.epsSq n))
          atTop (nhds 0) := by
        rw [h0]
        exact tendsto_finset_sum_complex _ fun m hm ↦ tendsto_finset_sum_complex K fun j hj ↦ by
          simpa using (hW_diff_zero m hm j hj).const_mul ((Γ j : ℂ) * (Γ m : ℂ))
      refine hsum.congr fun n ↦ ?_
      symm
      rw [(S.sol n).conj_lambda_mul_sum_w_subset K, Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hvan : ∑ j ∈ K, (Γ j : ℂ) * (Γ m : ℂ) * (S.seq n).W m u = 0 := by
        have h : ∑ j ∈ K, (Γ j : ℂ) * (Γ m : ℂ) * (S.seq n).W m u =
            (subsetVorticity Γ K : ℂ) * ((Γ m : ℂ) * (S.seq n).W m u) := by
          rw [subsetVorticity_apply, Complex.ofReal_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
        rw [h, hvK, Complex.ofReal_zero, zero_mul]
      rw [← sub_zero (∑ j ∈ K, (Γ j : ℂ) * (Γ m : ℂ) * (S.seq n).W m j), ← hvan,
        ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_sub, mul_div_assoc]
    have hconj_ne : conj Λ ≠ 0 := star_ne_zero.mpr (S.sol 0).lambda_ne_zero
    have h := hconj0.const_mul (conj Λ)⁻¹
    rw [mul_zero] at h
    exact h.congr fun n ↦ by field_simp [hconj_ne, S.epsSq_ne_zero n]
  -- Extract limits A = (Z_{uv}^*)⁻¹, B = (Z_{vw}^*)⁻¹, C = (Z_{wu}^*)⁻¹:
  have hZuv_ne : S.ZLim u v ≠ 0 := by simpa using hst_uv
  have hZvw_ne : S.ZLim v w ≠ 0 := by simpa using hst_vw
  have hZwu_ne : S.ZLim w u ≠ 0 := by
    have h := S.diagram.zStroke_symm u w ▸ hst_uw; simpa using h
  let A : ℂ := (S.ZLim u v)⁻¹
  let B : ℂ := (S.ZLim v w)⁻¹
  let C : ℂ := (S.ZLim w u)⁻¹
  have hlim_uv : Tendsto (fun n ↦ (S.seq n).wDiff u v / S.epsSq n) atTop (nhds A) := by
    simpa [huv, A] using S.tendsto_wDiff_div_epsSq_of_eq_or_zStroke (Or.inr hst_uv)
  have hlim_vw : Tendsto (fun n ↦ (S.seq n).wDiff v w / S.epsSq n) atTop (nhds B) := by
    simpa [hvw, B] using S.tendsto_wDiff_div_epsSq_of_eq_or_zStroke (Or.inr hst_vw)
  have hlim_wu : Tendsto (fun n ↦ (S.seq n).wDiff w u / S.epsSq n) atTop (nhds C) := by
    have hst_wu : S.diagram.zStroke w u = true := S.diagram.zStroke_symm u w ▸ hst_uw
    simpa [huw.symm, C] using S.tendsto_wDiff_div_epsSq_of_eq_or_zStroke (Or.inr hst_wu)
  -- Relate A, B, C via (∑_{j ∈ K} Γ_j w_j) / ε² → 0:
  have hrel1 : (Γ v : ℂ) * A - (Γ w : ℂ) * C = 0 := by
    have hcomb := (hlim_uv.const_mul (Γ v : ℂ)).sub (hlim_wu.const_mul (Γ w : ℂ))
    have heq : ∀ n, (Γ v : ℂ) * ((S.seq n).wDiff u v / S.epsSq n) -
          (Γ w : ℂ) * ((S.seq n).wDiff w u / S.epsSq n) =
        (∑ j ∈ K, (Γ j : ℂ) * (S.seq n).w j) / S.epsSq n := fun n ↦ by
      have hu_not : u ∉ ({v, w} : Finset (Fin N)) := by simp [huv, huw]
      rw [show K = insert u {v, w} from rfl, Finset.sum_insert hu_not, Finset.sum_pair hvw]
      have hgu : (Γ u : ℂ) = -(Γ v : ℂ) - (Γ w : ℂ) := by
        have h : Γ u = -Γ v - Γ w := by linarith [hsum_vort]
        exact_mod_cast h
      rw [hgu]
      simp only [ExtendedConfig.wDiff_apply]
      field_simp [S.epsSq_ne_zero n]
      ring
    exact tendsto_nhds_unique (hcomb.congr heq) hw_sum0
  have hrel2 : -(Γ u : ℂ) * A + (Γ w : ℂ) * B = 0 := by
    have hcomb := (hlim_uv.const_mul (-(Γ u : ℂ))).add (hlim_vw.const_mul (Γ w : ℂ))
    have heq : ∀ n, -(Γ u : ℂ) * ((S.seq n).wDiff u v / S.epsSq n) +
          (Γ w : ℂ) * ((S.seq n).wDiff v w / S.epsSq n) =
        (∑ j ∈ K, (Γ j : ℂ) * (S.seq n).w j) / S.epsSq n := fun n ↦ by
      have hu_not : u ∉ ({v, w} : Finset (Fin N)) := by simp [huv, huw]
      rw [show K = insert u {v, w} from rfl, Finset.sum_insert hu_not, Finset.sum_pair hvw]
      have hgv : (Γ v : ℂ) = -(Γ u : ℂ) - (Γ w : ℂ) := by
        have h : Γ v = -Γ u - Γ w := by linarith [hsum_vort]
        exact_mod_cast h
      rw [hgv]
      simp only [ExtendedConfig.wDiff_apply]
      field_simp [S.epsSq_ne_zero n]
      ring
    exact tendsto_nhds_unique (hcomb.congr heq) hw_sum0
  -- Express ZLim u v, ZLim v w, ZLim w u in terms of κ = A / Γ_w ≠ 0:
  have hgu : (Γ u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΓ u)
  have hgv : (Γ v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΓ v)
  have hgw : (Γ w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΓ w)
  have hA_ne : A ≠ 0 := inv_ne_zero hZuv_ne
  let κ : ℂ := A / (Γ w : ℂ)
  have hκ_ne : κ ≠ 0 := div_ne_zero hA_ne hgw
  have hA_eq : A = κ * (Γ w : ℂ) := by dsimp [κ]; field_simp [hgw]
  have hB_eq : B = κ * (Γ u : ℂ) := by
    apply mul_left_cancel₀ hgw
    linear_combination hrel2 + (Γ u : ℂ) * hA_eq
  have hC_eq : C = κ * (Γ v : ℂ) := by
    apply mul_left_cancel₀ hgw
    linear_combination -hrel1 + (Γ v : ℂ) * hA_eq
  have hZuv_val : S.ZLim u v = (κ * (Γ w : ℂ))⁻¹ := by
    rw [← inv_inv (S.ZLim u v)]; exact congrArg Inv.inv hA_eq
  have hZvw_val : S.ZLim v w = (κ * (Γ u : ℂ))⁻¹ := by
    rw [← inv_inv (S.ZLim v w)]; exact congrArg Inv.inv hB_eq
  have hZwu_val : S.ZLim w u = (κ * (Γ v : ℂ))⁻¹ := by
    rw [← inv_inv (S.ZLim w u)]; exact congrArg Inv.inv hC_eq
  -- Use eq_zLim u and eq_zLim w with zLim u = zLim w and isolation of K:
  have hiso_sum : ∀ a b c : Fin N, a ∈ K → b ∈ K → c ∈ K →
      a ≠ b → a ≠ c → b ≠ c →
      Λ * S.zLim a = (Γ b : ℂ) * S.ZLim b a + (Γ c : ℂ) * S.ZLim c a := by
    intro a b c haK hbK hcK hab hac hbc
    have heq := S.eq_zLim a
    have hb_er : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    have hc_er : c ∈ (Finset.univ.erase a).erase b :=
      Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
    rw [← Finset.add_sum_erase _ _ hb_er, ← Finset.add_sum_erase _ _ hc_er] at heq
    have hrest0 : ∑ m ∈ ((Finset.univ.erase a).erase b).erase c, (Γ m : ℂ) * S.ZLim m a = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmc : m ≠ c := (Finset.mem_erase.mp hm).1
      have hmb : m ≠ b := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
      have hma : m ≠ a :=
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))).1
      have hm_not : m ∉ K := by
        intro hmK
        have hK3 : ({a, b, c} : Finset (Fin N)) = K := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · exact le_of_eq (by
              rw [show K = {u, v, w} from rfl,
                Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw,
                Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc])
        rw [← hK3] at hmK
        simp [hma, hmb, hmc] at hmK
      have hst_f : S.diagram.zStroke m a = false :=
        S.diagram.zStroke_symm a m ▸ hisoZ a haK m hm_not
      have hZ0 : S.ZLim m a = 0 := by simpa using hst_f
      simp [hZ0]
    rw [hrest0, add_zero] at heq
    exact heq
  have hequ := hiso_sum u v w (by simp [K]) (by simp [K]) (by simp [K]) huv huw hvw
  have heqw := hiso_sum w u v (by simp [K]) (by simp [K]) (by simp [K]) huw.symm hvw.symm huv
  rw [S.ZLim_skew v u, hZuv_val, hZwu_val] at hequ
  rw [S.ZLim_skew u w, hZwu_val, hZvw_val, ← hzu_eq_w] at heqw
  have hdiffC := hequ.symm.trans heqw
  have hpolyC : (Γ u : ℂ) * ((Γ w : ℂ) ^ 2 - (Γ v : ℂ) ^ 2) -
      (Γ w : ℂ) * ((Γ v : ℂ) ^ 2 - (Γ u : ℂ) ^ 2) = 0 := by
    field_simp [hκ_ne, hgu, hgv, hgw] at hdiffC
    linear_combination hdiffC
  have hpolyR : Γ u * (Γ w ^ 2 - Γ v ^ 2) - Γ w * (Γ v ^ 2 - Γ u ^ 2) = 0 := by
    exact_mod_cast hpolyC
  have hgw_eq : Γ w = -Γ u - Γ v := by linarith [hsum_vort]
  have hquad : Γ v * ((Γ u + Γ v / 2) ^ 2 + 3 / 4 * Γ v ^ 2) = 0 := by
    rw [hgw_eq] at hpolyR
    linear_combination hpolyR
  have hpos : 0 < (Γ u + Γ v / 2) ^ 2 + 3 / 4 * Γ v ^ 2 := by
    have hv2 : 0 < Γ v ^ 2 := sq_pos_of_ne_zero (hΓ v)
    nlinarith [sq_nonneg (Γ u + Γ v / 2)]
  exact mul_ne_zero (hΓ v) hpos.ne' hquad

/-! ### Proposition 4.9 -/

/-- Strong $z$-only contradiction underlying **Proposition 4.9**: two disjoint $z$-isolated
$zw$-edges `{u, v}` and `{p, q}` with $z$-circled vertices cannot satisfy $1 \prec z_{ku}$ and
$1 \prec z_{kp}$ for all $k \notin \{u, v, p, q\}$. -/
theorem SingularSequence.not_forall_constOne_prec_zDiff_dumbbell
    {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ} (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0)
    {u v p q : Fin N} (huv : u ≠ v) (hpq : p ≠ q)
    (hup : u ≠ p) (huq : u ≠ q) (hvp : v ≠ p) (hvq : v ≠ q)
    (hzw_uv : S.diagram.isZWEdge u v = true)
    (hzw_pq : S.diagram.isZWEdge p q = true)
    (hcu : S.diagram.zCircle u = true) (hcv : S.diagram.zCircle v = true)
    (hcp : S.diagram.zCircle p = true) (hcq : S.diagram.zCircle q = true)
    (hiso_uv : S.diagram.IsIsolatedZComponent ({u, v} : Finset (Fin N)))
    (hiso_pq : S.diagram.IsIsolatedZComponent ({p, q} : Finset (Fin N))) :
    ¬ (∀ k : Fin N, k ∉ ({u, v, p, q} : Finset (Fin N)) →
      AsympPrec constOneSeq (fun n ↦ (S.seq n).zDiff k u) ∧
        AsympPrec constOneSeq (fun n ↦ (S.seq n).zDiff k p)) := by
  intro hall
  let J : Finset (Fin N) := {u, v, p, q}
  have hst_uv := Bool.and_eq_true_iff.mp hzw_uv
  have hst_pq := Bool.and_eq_true_iff.mp hzw_pq
  have hcl_uv : S.IsZClose u v := S.isZClose_of_wStroke hst_uv.2
  have hcl_pq : S.IsZClose p q := S.isZClose_of_wStroke hst_pq.2
  have hzu_eq_v : S.zLim u = S.zLim v := (S.isZClose_iff_zLim_eq u v).mp hcl_uv
  have hzp_eq_q : S.zLim p = S.zLim q := (S.isZClose_iff_zLim_eq p q).mp hcl_pq
  -- Rule IV on {u, v} and {p, q}: Γ_u + Γ_v = 0 and Γ_p + Γ_q = 0
  have hv_uv : Γ u + Γ v = 0 := by
    have hrule4 := (S.rule_IV hΓ hiso_uv).2
    have hfilt : ({u, v} : Finset (Fin N)).filter (fun k ↦ S.diagram.zCircle k = true) = {u, v} :=
      Finset.filter_true_of_mem fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
    rw [hfilt] at hrule4
    have h0 := hrule4 ⟨u, by simp⟩ fun i hi j hj ↦ by
      rw [S.isZClose_iff_zLim_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [hzu_eq_v]
    rwa [subsetVorticity_apply, Finset.sum_pair huv] at h0
  have hv_pq : Γ p + Γ q = 0 := by
    have hrule4 := (S.rule_IV hΓ hiso_pq).2
    have hfilt : ({p, q} : Finset (Fin N)).filter (fun k ↦ S.diagram.zCircle k = true) = {p, q} :=
      Finset.filter_true_of_mem fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
    rw [hfilt] at hrule4
    have h0 := hrule4 ⟨p, by simp⟩ fun i hi j hj ↦ by
      rw [S.isZClose_iff_zLim_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [hzp_eq_q]
    rwa [subsetVorticity_apply, Finset.sum_pair hpq] at h0
  have hZuv_ne : S.ZLim u v ≠ 0 := by simpa using hst_uv.1
  have hZpq_ne : S.ZLim p q ≠ 0 := by simpa using hst_pq.1
  -- Step 1: Prove zLim u = zLim p using conj_lambda_mul_wDiff huv divided by ε²
  have hzu_eq_p : S.zLim u = S.zLim p := by
    by_contra hne_lim
    have hnot_pu : ¬ S.IsZClose p u := fun hcl ↦
      hne_lim ((S.isZClose_iff_zLim_eq p u).mp hcl).symm
    have hnot_qu : ¬ S.IsZClose q u := fun hcl ↦
      hne_lim (hzp_eq_q.trans ((S.isZClose_iff_zLim_eq q u).mp hcl)).symm
    have hterm_zero : ∀ m ∈ (Finset.univ.erase v).erase u,
        Tendsto (fun n ↦ ((S.seq n).W m v - (S.seq n).W m u) / S.epsSq n) atTop (nhds 0) := by
      intro m hm
      have hmu : m ≠ u := (Finset.mem_erase.mp hm).1
      have hmv : m ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
      have hprec_m : AsympPrec constOneSeq (fun n ↦ (S.seq n).zDiff m u) := by
        by_cases hmp : m = p
        · subst hmp; exact S.constOne_asympPrec_zDiff_of_not_isZClose hnot_pu
        · by_cases hmq : m = q
          · subst hmq; exact S.constOne_asympPrec_zDiff_of_not_isZClose hnot_qu
          · exact (hall m (by simp [hmu, hmv, hmp, hmq])).1
      exact S.tendsto_W_sub_div_epsSq_zero hmu hmv hprec_m (Or.inr hst_uv.2)
    have hrhs0 : Tendsto (fun n ↦ conj Λ * ((S.seq n).wDiff u v / S.epsSq n))
        atTop (nhds 0) := by
      have h0 : (0 : ℂ) = ∑ m ∈ (Finset.univ.erase v).erase u, (0 : ℂ) := by simp
      have hsum : Tendsto (fun n ↦ ∑ m ∈ (Finset.univ.erase v).erase u,
            (Γ m : ℂ) * (((S.seq n).W m v - (S.seq n).W m u) / S.epsSq n))
          atTop (nhds 0) := by
        rw [h0]
        exact tendsto_finset_sum_complex _ fun m hm ↦ by
          simpa using (hterm_zero m hm).const_mul (Γ m : ℂ)
      refine hsum.congr fun n ↦ ?_
      have heq := (S.sol n).conj_lambda_mul_wDiff huv
      rw [hv_uv, Complex.ofReal_zero, zero_mul, zero_add] at heq
      rw [← mul_div_assoc, heq, Finset.sum_div]
      exact Finset.sum_congr rfl fun m _ ↦ (mul_div_assoc _ _ _).symm
    have hlhs_ne : Tendsto (fun n ↦ conj Λ * ((S.seq n).wDiff u v / S.epsSq n))
        atTop (nhds (conj Λ * (S.ZLim u v)⁻¹)) := by
      have hw := S.tendsto_wDiff_div_epsSq_of_eq_or_zStroke (Or.inr hst_uv.1)
      simp only [huv, ↓reduceIte] at hw
      exact hw.const_mul (conj Λ)
    have heq0 := tendsto_nhds_unique hlhs_ne hrhs0
    exact mul_ne_zero (star_ne_zero.mpr (S.sol 0).lambda_ne_zero) (inv_ne_zero hZuv_ne) heq0
  -- Step 2: eq_zLim v and eq_zLim q give Γ_u * ZLim u v = Γ_p * ZLim p q
  have hZ_rel1 : (Γ u : ℂ) * S.ZLim u v = (Γ p : ℂ) * S.ZLim p q := by
    have heqv : Λ * S.zLim v = (Γ u : ℂ) * S.ZLim u v := by
      have heq := S.eq_zLim v
      have hu_er : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
      rw [← Finset.add_sum_erase _ _ hu_er] at heq
      have h0 : ∑ m ∈ (Finset.univ.erase v).erase u, (Γ m : ℂ) * S.ZLim m v = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmu : m ≠ u := (Finset.mem_erase.mp hm).1
        have hmv : m ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
        have hf : S.diagram.zStroke m v = false :=
          S.diagram.zStroke_symm v m ▸ hiso_uv v (by simp) m (by simp [hmu, hmv])
        have hZ0 : S.ZLim m v = 0 := by simpa using hf
        simp [hZ0]
      rw [h0, add_zero] at heq; exact heq
    have heqq : Λ * S.zLim q = (Γ p : ℂ) * S.ZLim p q := by
      have heq := S.eq_zLim q
      have hp_er : p ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩
      rw [← Finset.add_sum_erase _ _ hp_er] at heq
      have h0 : ∑ m ∈ (Finset.univ.erase q).erase p, (Γ m : ℂ) * S.ZLim m q = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmp : m ≠ p := (Finset.mem_erase.mp hm).1
        have hmq : m ≠ q := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
        have hf : S.diagram.zStroke m q = false :=
          S.diagram.zStroke_symm q m ▸ hiso_pq q (by simp) m (by simp [hmp, hmq])
        have hZ0 : S.ZLim m q = 0 := by simpa using hf
        simp [hZ0]
      rw [h0, add_zero] at heq; exact heq
    have hzv_eq_zq : S.zLim v = S.zLim q := hzu_eq_v.symm.trans (hzu_eq_p.trans hzp_eq_q)
    exact heqv.symm.trans (hzv_eq_zq ▸ heqq)
  -- Step 3: conj_lambda_mul_sum_w_subset J / ε² gives Γ_u (Z_{uv}^*)⁻¹ + Γ_p (Z_{pq}^*)⁻¹ = 0
  have hZ_rel2 : (Γ u : ℂ) * (S.ZLim u v)⁻¹ + (Γ p : ℂ) * (S.ZLim p q)⁻¹ = 0 := by
    have hrhs0 : Tendsto (fun n ↦ (conj Λ * ∑ j ∈ J, (Γ j : ℂ) * (S.seq n).w j) / S.epsSq n)
        atTop (nhds 0) := by
      have hm_lim : ∀ m ∈ Finset.univ \ J, Tendsto (fun n ↦
            (Γ u : ℂ) * (Γ m : ℂ) * (((S.seq n).W m u - (S.seq n).W m v) / S.epsSq n) +
            (Γ p : ℂ) * (Γ m : ℂ) * (((S.seq n).W m p - (S.seq n).W m q) / S.epsSq n))
          atTop (nhds 0) := by
        intro m hm
        have hm_not : m ∉ J := (Finset.mem_sdiff.mp hm).2
        have hmu : m ≠ u := fun h ↦ hm_not (by simp [J, h])
        have hmv : m ≠ v := fun h ↦ hm_not (by simp [J, h])
        have hmp : m ≠ p := fun h ↦ hm_not (by simp [J, h])
        have hmq : m ≠ q := fun h ↦ hm_not (by simp [J, h])
        have h1 := S.tendsto_W_sub_div_epsSq_zero hmu hmv (hall m hm_not).1 (Or.inr hst_uv.2)
        have h2 := S.tendsto_W_sub_div_epsSq_zero hmp hmq (hall m hm_not).2 (Or.inr hst_pq.2)
        have hc1 : Tendsto (fun n ↦ ((S.seq n).W m u - (S.seq n).W m v) / S.epsSq n)
            atTop (nhds 0) := by
          simpa using h1.neg.congr fun n ↦ by rw [← neg_div, neg_sub]
        have hc2 : Tendsto (fun n ↦ ((S.seq n).W m p - (S.seq n).W m q) / S.epsSq n)
            atTop (nhds 0) := by
          simpa using h2.neg.congr fun n ↦ by rw [← neg_div, neg_sub]
        simpa using (hc1.const_mul ((Γ u : ℂ) * (Γ m : ℂ))).add
          (hc2.const_mul ((Γ p : ℂ) * (Γ m : ℂ)))
      have h0 : (0 : ℂ) = ∑ m ∈ Finset.univ \ J, (0 : ℂ) := by simp
      have hsum : Tendsto (fun n ↦ ∑ m ∈ Finset.univ \ J,
            ((Γ u : ℂ) * (Γ m : ℂ) * (((S.seq n).W m u - (S.seq n).W m v) / S.epsSq n) +
              (Γ p : ℂ) * (Γ m : ℂ) * (((S.seq n).W m p - (S.seq n).W m q) / S.epsSq n)))
          atTop (nhds 0) := by
        rw [h0]; exact tendsto_finset_sum_complex _ hm_lim
      refine hsum.congr fun n ↦ ?_
      symm
      rw [(S.sol n).conj_lambda_mul_sum_w_subset J, Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have huJ : u ∉ ({v, p, q} : Finset (Fin N)) := by simp [huv, hup, huq]
      have hvJ : v ∉ ({p, q} : Finset (Fin N)) := by simp [hvp, hvq]
      rw [show J = insert u (insert v {p, q}) from rfl, Finset.sum_insert huJ,
        Finset.sum_insert hvJ, Finset.sum_pair hpq]
      have hgv : (Γ v : ℂ) = -(Γ u : ℂ) := by exact_mod_cast eq_neg_of_add_eq_zero_right hv_uv
      have hgq : (Γ q : ℂ) = -(Γ p : ℂ) := by exact_mod_cast eq_neg_of_add_eq_zero_right hv_pq
      rw [hgv, hgq]
      field_simp [S.epsSq_ne_zero n]
      ring
    have hw_uv := S.tendsto_wDiff_div_epsSq_of_eq_or_zStroke (Or.inr hst_uv.1)
    have hw_pq := S.tendsto_wDiff_div_epsSq_of_eq_or_zStroke (Or.inr hst_pq.1)
    simp only [huv, hpq, ↓reduceIte] at hw_uv hw_pq
    have hlhs := (((hw_uv.const_mul (-(Γ u : ℂ))).add
      (hw_pq.const_mul (-(Γ p : ℂ)))).const_mul (conj Λ))
    have hlhs' : Tendsto (fun n ↦ (conj Λ * ∑ j ∈ J, (Γ j : ℂ) * (S.seq n).w j) / S.epsSq n)
        atTop (nhds (conj Λ * (-(Γ u : ℂ) * (S.ZLim u v)⁻¹ + -(Γ p : ℂ) * (S.ZLim p q)⁻¹))) := by
      refine hlhs.congr fun n ↦ ?_
      have huJ : u ∉ ({v, p, q} : Finset (Fin N)) := by simp [huv, hup, huq]
      have hvJ : v ∉ ({p, q} : Finset (Fin N)) := by simp [hvp, hvq]
      rw [show J = insert u (insert v {p, q}) from rfl, Finset.sum_insert huJ,
        Finset.sum_insert hvJ, Finset.sum_pair hpq]
      have hgv : (Γ v : ℂ) = -(Γ u : ℂ) := by exact_mod_cast eq_neg_of_add_eq_zero_right hv_uv
      have hgq : (Γ q : ℂ) = -(Γ p : ℂ) := by exact_mod_cast eq_neg_of_add_eq_zero_right hv_pq
      rw [hgv, hgq]
      simp only [ExtendedConfig.wDiff_apply]
      field_simp [S.epsSq_ne_zero n]
      ring
    have heq0 := (mul_eq_zero.mp (tendsto_nhds_unique hlhs' hrhs0)).resolve_left
      (star_ne_zero.mpr (S.sol 0).lambda_ne_zero)
    linear_combination -heq0
  -- Step 4: Combine hZ_rel1 and hZ_rel2 to obtain (Γ_u² + Γ_p²) * Z_{uv}^* = 0, contradiction!
  have hsqC : ((Γ u : ℂ) ^ 2 + (Γ p : ℂ) ^ 2) * S.ZLim u v = 0 := by
    field_simp [hZuv_ne, hZpq_ne] at hZ_rel2
    linear_combination (Γ u : ℂ) * hZ_rel1 + (Γ p : ℂ) * hZ_rel2
  have hsq0 : Γ u ^ 2 + Γ p ^ 2 = 0 :=
    Complex.ofReal_eq_zero.mp (by simpa using (mul_eq_zero.mp hsqC).resolve_right hZuv_ne)
  have hpos : 0 < Γ u ^ 2 + Γ p ^ 2 :=
    add_pos (sq_pos_of_ne_zero (hΓ u)) (sq_pos_of_ne_zero (hΓ p))
  exact hpos.ne' hsq0

/-- **Proposition 4.9** (`\label{Prp:dumbbell}`, lines 692–719): If `{u, v}` and `{p, q}` are two
disjoint $z$-isolated $zw$-edges of $z$- and $w$-circled vertices, there exists $k \notin
\{u, v, p, q\}$ and a strictly increasing subsequence along which at least one of $z_{ku}, w_{ku},
z_{kp}, w_{kp}$ is bounded ($\preceq 1$). -/
theorem SingularSequence.prp_dumbbell {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0)
    {u v p q : Fin N} (huv : u ≠ v) (hpq : p ≠ q)
    (hup : u ≠ p) (huq : u ≠ q) (hvp : v ≠ p) (hvq : v ≠ q)
    (hzw_uv : S.diagram.isZWEdge u v = true)
    (hzw_pq : S.diagram.isZWEdge p q = true)
    (hcu : S.diagram.zCircle u = true) (hcv : S.diagram.zCircle v = true)
    (hcp : S.diagram.zCircle p = true) (hcq : S.diagram.zCircle q = true)
    (_hwu : S.diagram.wCircle u = true) (_hwv : S.diagram.wCircle v = true)
    (_hwp : S.diagram.wCircle p = true) (_hwq : S.diagram.wCircle q = true)
    (hiso_uv : S.diagram.IsIsolatedZComponent ({u, v} : Finset (Fin N)))
    (hiso_pq : S.diagram.IsIsolatedZComponent ({p, q} : Finset (Fin N))) :
    ∃ (k : Fin N) (φ : ℕ → ℕ), StrictMono φ ∧ k ∉ ({u, v, p, q} : Finset (Fin N)) ∧
      (AsympPrecEq (fun n ↦ (S.seq (φ n)).zDiff k u) constOneSeq ∨
        AsympPrecEq (fun n ↦ (S.seq (φ n)).wDiff k u) constOneSeq ∨
        AsympPrecEq (fun n ↦ (S.seq (φ n)).zDiff k p) constOneSeq ∨
        AsympPrecEq (fun n ↦ (S.seq (φ n)).wDiff k p) constOneSeq) := by
  have hnot := S.not_forall_constOne_prec_zDiff_dumbbell hΓ huv hpq hup huq hvp hvq
    hzw_uv hzw_pq hcu hcv hcp hcq hiso_uv hiso_pq
  have hex : ∃ k : Fin N, k ∉ ({u, v, p, q} : Finset (Fin N)) ∧
      (¬ AsympPrec constOneSeq (fun n ↦ (S.seq n).zDiff k u) ∨
        ¬ AsympPrec constOneSeq (fun n ↦ (S.seq n).zDiff k p)) := by
    by_contra hno
    exact hnot fun k hk ↦ ⟨by_contra fun h1 ↦ hno ⟨k, hk, Or.inl h1⟩,
      by_contra fun h2 ↦ hno ⟨k, hk, Or.inr h2⟩⟩
  obtain ⟨k, hk, h1 | h2⟩ := hex
  · obtain ⟨φ, hφ, hp1⟩ := exists_subseq_asympPrecEq_constOne_of_not_asympPrec h1
    exact ⟨k, φ, hφ, hk, Or.inl hp1⟩
  · obtain ⟨φ, hφ, hp2⟩ := exists_subseq_asympPrecEq_constOne_of_not_asympPrec h2
    exact ⟨k, φ, hφ, hk, Or.inr (Or.inr (Or.inl hp2))⟩

/-- Five-vortex impossibility corollary of **Proposition 4.9** (used in Section 5.2 line 843 to
exclude Figure 3 left, and via `swapZW` in Section 5.4.3 line 1019 to exclude Figure 6 fourth):
for $N = 5$, two disjoint $z$-isolated $zw$-edges of $z$-circled vertices cannot occur. -/
theorem SingularSequence.prp_dumbbell_five_false {Γ : Fin 5 → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0)
    {u v p q : Fin 5} (huv : u ≠ v) (hpq : p ≠ q)
    (hup : u ≠ p) (huq : u ≠ q) (hvp : v ≠ p) (hvq : v ≠ q)
    (hzw_uv : S.diagram.isZWEdge u v = true)
    (hzw_pq : S.diagram.isZWEdge p q = true)
    (hcu : S.diagram.zCircle u = true) (hcv : S.diagram.zCircle v = true)
    (hcp : S.diagram.zCircle p = true) (hcq : S.diagram.zCircle q = true)
    (hiso_uv : S.diagram.IsIsolatedZComponent ({u, v} : Finset (Fin 5)))
    (hiso_pq : S.diagram.IsIsolatedZComponent ({p, q} : Finset (Fin 5))) :
    False := by
  apply S.not_forall_constOne_prec_zDiff_dumbbell hΓ huv hpq hup huq hvp hvq
    hzw_uv hzw_pq hcu hcv hcp hcq hiso_uv hiso_pq
  intro k hk
  -- In Fin 5, k ∉ {u, v, p, q} has no z-strokes at all, so zCircle k = false by Rule I:
  have hcr : S.diagram.zCircle k = false := by
    by_contra hnot_f
    have hck : S.diagram.zCircle k = true := Bool.eq_true_of_not_eq_false hnot_f
    obtain ⟨j, hjk, hst⟩ := S.rule_I_circle_has_stroke hck
    by_cases hj_uv : j ∈ ({u, v} : Finset (Fin 5))
    · have hk_not : k ∉ ({u, v} : Finset (Fin 5)) := fun h ↦
        hk (by simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)
      have hf := hiso_uv j hj_uv k hk_not
      rw [hst] at hf; exact Bool.noConfusion hf
    · by_cases hj_pq : j ∈ ({p, q} : Finset (Fin 5))
      · have hk_not : k ∉ ({p, q} : Finset (Fin 5)) := fun h ↦
          hk (by simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)
        have hf := hiso_pq j hj_pq k hk_not
        rw [hst] at hf; exact Bool.noConfusion hf
      · -- {j, k, u, v, p, q} would be 6 distinct elements of Fin 5!
        have hcard6 : 6 ≤ (Finset.univ : Finset (Fin 5)).card := by
          have hj_not : j ∉ ({k, u, v, p, q} : Finset (Fin 5)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj_uv hj_pq hk ⊢
            tauto
          have hc : ({j, k, u, v, p, q} : Finset (Fin 5)).card = 6 := by
            rw [Finset.card_insert_of_notMem hj_not, Finset.card_insert_of_notMem hk,
              Finset.card_insert_of_notMem (by simp [huv, hup, huq]),
              Finset.card_insert_of_notMem (by simp [hvp, hvq]),
              Finset.card_pair hpq]
          exact hc ▸ Finset.card_le_univ _
        simp at hcard6
  have hnot_u : ¬ S.IsZClose k u := by
    intro hcl; have h := S.rule_II hcl; rw [hcr, hcu] at h; exact Bool.noConfusion h
  have hnot_p : ¬ S.IsZClose k p := by
    intro hcl; have h := S.rule_II hcl; rw [hcr, hcp] at h; exact Bool.noConfusion h
  exact ⟨S.constOne_asympPrec_zDiff_of_not_isZClose hnot_u,
    S.constOne_asympPrec_zDiff_of_not_isZClose hnot_p⟩

/-! ### Proposition 4.10 -/

/-- **Proposition 4.10** (`\label{Prp:quadrilateral}`, lines 722–755): Assume a quadrilateral with
distinct vertices `u, v, p, q` is fully $z$- and $w$-stroked, fully $w$-circled, and isolated in
the $w$-diagram. Then there exists $k \notin \{u, v, p, q\}$ with $\neg (1 \prec w_{ku})$, and
hence a strictly increasing subsequence along which $w_{ku} \preceq 1$. -/
theorem SingularSequence.prp_quadrilateral {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0)
    {u v p q : Fin N} (huv : u ≠ v) (hpq : p ≠ q)
    (hup : u ≠ p) (huq : u ≠ q) (hvp : v ≠ p) (hvq : v ≠ q)
    (hfullZW : ∀ i ∈ ({u, v, p, q} : Finset (Fin N)),
      ∀ j ∈ ({u, v, p, q} : Finset (Fin N)), i ≠ j → S.diagram.isZWEdge i j = true)
    (hwc : ∀ k ∈ ({u, v, p, q} : Finset (Fin N)), S.diagram.wCircle k = true)
    (hisoW : S.diagram.IsIsolatedWComponent ({u, v, p, q} : Finset (Fin N))) :
    (∃ k : Fin N, k ∉ ({u, v, p, q} : Finset (Fin N)) ∧
      ¬ AsympPrec constOneSeq (fun n ↦ (S.seq n).wDiff k u)) ∧
    (∃ (k : Fin N) (φ : ℕ → ℕ), StrictMono φ ∧ k ∉ ({u, v, p, q} : Finset (Fin N)) ∧
      AsympPrecEq (fun n ↦ (S.seq (φ n)).wDiff k u) constOneSeq) := by
  let K : Finset (Fin N) := {u, v, p, q}
  have _ : (huv = huv ∧ hpq = hpq ∧ hup = hup ∧ huq = huq ∧ hvp = hvp ∧ hvq = hvq) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hnot_all := S.swapZW.not_forall_constOne_prec_of_isolated_fullyStroked hΓ
    (show u ∈ K by simp [K]) hisoW
    (fun i hi j hj hij ↦ (Bool.and_eq_true_iff.mp (hfullZW i hi j hj hij)).2)
    (fun i hi j hj hij ↦ (Bool.and_eq_true_iff.mp (hfullZW i hi j hj hij)).1)
    hwc
  have hex : ∃ k : Fin N, k ∉ K ∧ ¬ AsympPrec constOneSeq (fun n ↦ (S.seq n).wDiff k u) := by
    by_contra hno
    exact hnot_all fun k hk ↦ by_contra fun hn ↦ hno ⟨k, hk, hn⟩
  obtain ⟨k, hk, hnot_k⟩ := hex
  obtain ⟨φ, hφ, hprecEq⟩ := exists_subseq_asympPrecEq_constOne_of_not_asympPrec hnot_k
  exact ⟨⟨k, hk, hnot_k⟩, ⟨k, φ, hφ, hk, hprecEq⟩⟩

/-- Diagram-level exclusion corollary of **Proposition 4.10** (used in Section 5.6.1 line 1212 to
exclude Figure 10 right): if `{u, v, p, q}` satisfies Proposition 4.10 and every external vertex
$k \notin \{u, v, p, q\}$ is not $w$-circled, we get an immediate contradiction. -/
theorem SingularSequence.prp_quadrilateral_uncircled_rest_false {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0)
    {u v p q : Fin N} (huv : u ≠ v) (hpq : p ≠ q)
    (hup : u ≠ p) (huq : u ≠ q) (hvp : v ≠ p) (hvq : v ≠ q)
    (hfullZW : ∀ i ∈ ({u, v, p, q} : Finset (Fin N)),
      ∀ j ∈ ({u, v, p, q} : Finset (Fin N)), i ≠ j → S.diagram.isZWEdge i j = true)
    (hwc : ∀ k ∈ ({u, v, p, q} : Finset (Fin N)), S.diagram.wCircle k = true)
    (hisoW : S.diagram.IsIsolatedWComponent ({u, v, p, q} : Finset (Fin N)))
    (huncircW : ∀ k : Fin N, k ∉ ({u, v, p, q} : Finset (Fin N)) → S.diagram.wCircle k = false) :
    False := by
  obtain ⟨⟨k, hk, hnot_prec⟩, _⟩ :=
    S.prp_quadrilateral hΓ huv hpq hup huq hvp hvq hfullZW hwc hisoW
  have hnot_cl : ¬ S.swapZW.IsZClose k u := by
    intro hcl
    have heq := S.swapZW.rule_II hcl
    have hwu : S.swapZW.diagram.zCircle u = true := hwc u (by simp)
    have hwk : S.swapZW.diagram.zCircle k = false := huncircW k hk
    rw [hwk, hwu] at heq
    exact Bool.noConfusion heq
  exact hnot_prec (S.swapZW.constOne_asympPrec_zDiff_of_not_isZClose hnot_cl)

/-! ### Uncircled-Apex Isolated $z$-Triangle Lemma (Section 5.4.2, line 983) -/

/-- If `{u, v, d}` is an isolated component in the $z$-diagram with $z$-stroke `(u, d)`,
`zCircle u = true`, `zCircle v = true`, and `zCircle d = false`, then $\Gamma_u + \Gamma_v \neq 0$
(generalizing Corollary 4.2 to the case where an external vertex may also be $z$-close to `u, v`,
used at Section 5.4.2 line 983). -/
theorem SingularSequence.isolated_zTriangle_two_circles_sum_ne_zero
    {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ} (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0)
    {u v d : Fin N} (huv : u ≠ v) (hud : u ≠ d) (hvd : v ≠ d)
    (hst_ud : S.diagram.zStroke u d = true)
    (hisoZ : S.diagram.IsIsolatedZComponent ({u, v, d} : Finset (Fin N)))
    (_hcu : S.diagram.zCircle u = true) (_hcv : S.diagram.zCircle v = true)
    (hcd : S.diagram.zCircle d = false) :
    Γ u + Γ v ≠ 0 := by
  intro hzero
  have hgv : Γ v = -Γ u := eq_neg_of_add_eq_zero_right hzero
  have hzd0 : S.zLim d = 0 := by simpa using hcd
  -- From eq_zLim d = 0 and isolation of {u, v, d}: Γ_u * ZLim u d + Γ_v * ZLim v d = 0
  have hZ_eq : S.ZLim u d = S.ZLim v d := by
    have heq := S.eq_zLim d
    rw [hzd0, mul_zero] at heq
    have hu_er : u ∈ Finset.univ.erase d := Finset.mem_erase.mpr ⟨hud, Finset.mem_univ u⟩
    have hv_er : v ∈ (Finset.univ.erase d).erase u :=
      Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_erase.mpr ⟨hvd, Finset.mem_univ v⟩⟩
    rw [← Finset.add_sum_erase _ _ hu_er, ← Finset.add_sum_erase _ _ hv_er] at heq
    have h0 : ∑ m ∈ ((Finset.univ.erase d).erase u).erase v, (Γ m : ℂ) * S.ZLim m d = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmv : m ≠ v := (Finset.mem_erase.mp hm).1
      have hmu : m ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
      have hmd : m ≠ d :=
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))).1
      have hf : S.diagram.zStroke m d = false :=
        S.diagram.zStroke_symm d m ▸ hisoZ d (by simp) m (by simp [hmu, hmv, hmd])
      have hZ0 : S.ZLim m d = 0 := by simpa using hf
      simp [hZ0]
    rw [h0, add_zero, hgv, Complex.ofReal_neg] at heq
    have hdiff : (Γ u : ℂ) * (S.ZLim u d - S.ZLim v d) = 0 := by linear_combination -heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (Complex.ofReal_ne_zero.mpr (hΓ u)))
  have hZud_ne : S.ZLim u d ≠ 0 := by simpa using hst_ud
  have hst_vd : S.diagram.zStroke v d = true := by simp [← hZ_eq, hZud_ne]
  have hw_ud := S.tendsto_wDiff_div_epsSq_of_eq_or_zStroke (Or.inr hst_ud)
  have hw_vd := S.tendsto_wDiff_div_epsSq_of_eq_or_zStroke (Or.inr hst_vd)
  simp only [hud, hvd, ↓reduceIte, ← hZ_eq] at hw_ud hw_vd
  have hw_uv0 : Tendsto (fun n ↦ (S.seq n).wDiff u v / S.epsSq n) atTop (nhds 0) := by
    have hsub := hw_ud.sub hw_vd
    rw [sub_self] at hsub
    refine hsub.congr fun n ↦ ?_
    rw [← sub_div]
    congr 1
    simp [ExtendedConfig.wDiff_apply]
  have hnorm0 : Tendsto (fun n ↦ ‖(S.seq n).wDiff u v / S.epsSq n‖) atTop (nhds 0) := by
    simpa using hw_uv0.norm
  obtain ⟨n, hn⟩ := (hnorm0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  rw [norm_div, S.norm_epsSq n, div_inv_eq_mul] at hn
  have hlo := (S.inv_normZ_le_norm_diff huv n).2
  have h1 : 1 ≤ ‖(S.seq n).wDiff u v‖ * (S.seq n).normZ := by
    have hpos : 0 < (S.seq n).normZ := S.normZ_pos n
    calc (1 : ℝ) = ((S.seq n).normZ)⁻¹ * (S.seq n).normZ :=
          (inv_mul_cancel₀ hpos.ne').symm
      _ ≤ ‖(S.seq n).wDiff u v‖ * (S.seq n).normZ :=
          mul_le_mul_of_nonneg_right hlo hpos.le
  linarith

end Papers.arxiv_2411_09715
