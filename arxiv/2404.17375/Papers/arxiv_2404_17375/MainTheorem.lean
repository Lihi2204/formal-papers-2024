module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. I. Kostyukova, "Properties of the
   complementarity set for the cone of copositive matrices", arXiv:2404.17375 (v1),
   https://arxiv.org/abs/2404.17375v1, DOI: https://doi.org/10.1080/02331934.2024.2448312.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17375.DefiningEquations

/-!
# Sufficiency of the Defining Equations and Local Characterization (Theorems 4.2 & 4.3)

This module formalizes the remainder of Section 4 of O. I. Kostyukova, *Properties
of the complementarity set for the cone of copositive matrices* (`arXiv:2404.17375v1`) under
standard Lean axioms:

1. **Theorem 4.2**: `theorem_PP4Z`, proving that near $(X^0, U^0)$ with
   $T_a(X^0) \ne \emptyset$ satisfying Assumptions j)–jjj), any curve $(X(\varepsilon),
   W(s, \varepsilon))_{s \in S}$ converging to $(X^0, \mathcal{A}(U^0(s), s))$ and solving the
   block anticommutator equations $\mathcal{A}(X(\varepsilon), s) W(s, \varepsilon) +
   W(s, \varepsilon) \mathcal{A}(X(\varepsilon), s) = 0$ yields $X(\varepsilon) \in
   \mathcal{COP}(p)$, $W(s, \varepsilon) \in \mathcal{CP}(p(s))$, and
   $(X(\varepsilon), \sum_{s \in S} \mathcal{B}(W(s, \varepsilon), s)) \in
   \mathbb{C}(\mathcal{COP}(p))$ for small $\varepsilon \ge 0$.
2. **Theorem 4.3**: `theorem_PP3`, combining `theorem_PP3Z_nhds` and
   `theorem_PP4Z` via compactness and `IsFaceSpanIndependent` to prove that near $(X^0, U^0)$
   satisfying Assumptions j)–jjj), a pair $(X, U) \in \mathbb{S}(p) \times \mathbb{S}(p)$ belongs
   to $\mathbb{C}(\mathcal{COP}(p))$ if and only if it satisfies the block anticommutator and
   zero-extension system.
3. **Interior case $T_a(X^0) = \emptyset$**: `theorem_PP3_interior`, proving that when
   $T_a(X^0) = \emptyset$, $U^0 = 0$ and $(X, U) \in \mathbb{C}(\mathcal{COP}(p))$ holds near
   $(X^0, U^0)$ if and only if $U = 0$.
4. **Worked $p = 3$ non-PSD example**: `workedExX0`, `workedExU0`, `workedExTau`, `workedExPart`,
   `workedExUPart`, `workedEx_assumptions_j_jj_jjj` (jointly verifying Assumptions j)–jjj) for a
   strictly copositive non-PSD matrix $X^0 \notin \mathbb{S}_+(3)$), and
   `workedEx_defining_system_iff` (explicit $2 \times 2$ defining system
   `(\ref{sys1})`–`(\ref{sys2})` and entrywise parametrization of $(X, U)$).

## Main declarations

- `Papers.arxiv_2404_17375.theorem_PP4Z`,
  `Papers.arxiv_2404_17375.theorem_PP3`,
  `Papers.arxiv_2404_17375.theorem_PP3_interior`.
- `Papers.arxiv_2404_17375.workedExX0`, `Papers.arxiv_2404_17375.workedExU0`,
  `Papers.arxiv_2404_17375.workedExTau`, `Papers.arxiv_2404_17375.workedExPart`,
  `Papers.arxiv_2404_17375.workedExUPart`,
  `Papers.arxiv_2404_17375.workedEx_assumptions_j_jj_jjj`,
  `Papers.arxiv_2404_17375.workedEx_defining_system_iff`.

## Source correspondence

`Complement.tex`, Section 4 (`\label{S-4}`, lines 572–811):
- Theorem 4.2 (`\label{PP4Z}`, lines 572–705): `theorem_PP4Z`.
- Theorem 4.3 (`\label{PP3}`, lines 707–716): `theorem_PP3`.
- Interior case $T_a(X^0) = \emptyset$ (lines 733–737): `theorem_PP3_interior`.
- Worked $p = 3$ example (`\label{sys1}`, lines 741–811):
  `workedEx_assumptions_j_jj_jjj`, `workedEx_defining_system_iff`.

## Formalization Notes

None.
-/

public section

open Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2404_17375

/-! ### 1. Theorem 4.2: Local sufficiency of the defining equations -/

section TheoremPP4Z

private lemma abs_toMatrix_apply_le_norm {P : Type*} [Fintype P] (X : Matrix.SymmFrobenius P)
    (i j : P) : |X.toMatrix i j| ≤ ‖X‖ := by
  have hsq : X.toMatrix i j ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.SymmFrobenius.inner_eq_trace_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have hrow : X.toMatrix i j ^ 2 ≤ ∑ q : P, X.toMatrix i q * X.toMatrix q i := by
      simpa only [X.toMatrix_apply_comm j i, ← sq] using Finset.single_le_sum
        (f := fun q : P ↦ X.toMatrix i q * X.toMatrix q i)
        (fun q _ ↦ by rw [X.toMatrix_apply_comm q i]; exact mul_self_nonneg _) (Finset.mem_univ j)
    exact hrow.trans (Finset.single_le_sum
      (f := fun k : P ↦ ∑ q : P, X.toMatrix k q * X.toMatrix q k)
      (fun k _ ↦ Finset.sum_nonneg fun q _ ↦ by
        rw [X.toMatrix_apply_comm q k]; exact mul_self_nonneg _) (Finset.mem_univ i))
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (norm_nonneg X))

private lemma abs_dotProduct_mulVec_le_norm_mul_l1Norm {P : Type*} [Fintype P]
    (X : Matrix.SymmFrobenius P) (u v : P → ℝ) :
    |u ⬝ᵥ (X.toMatrix *ᵥ v)| ≤ ‖X‖ * l1Norm u * l1Norm v := by
  change |∑ i : P, u i * ∑ j : P, X.toMatrix i j * v j| ≤ ‖X‖ * l1Norm u * l1Norm v
  calc |∑ i : P, u i * ∑ j : P, X.toMatrix i j * v j|
    _ ≤ ∑ i : P, |u i * ∑ j : P, X.toMatrix i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : P, |u i| * ∑ j : P, |X.toMatrix i j * v j| := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ ∑ i : P, |u i| * ∑ j : P, ‖X‖ * |v j| := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_toMatrix_apply_le_norm X i j)
            (abs_nonneg _)) (abs_nonneg _)
    _ = ‖X‖ * l1Norm u * l1Norm v := by
        simp only [l1Norm_def, ← Finset.mul_sum, ← Finset.sum_mul]; ring

private lemma tendsto_quadForm_of_tendsto {P : Type*} [Fintype P] {α : Type*} {l : Filter α}
    {X : α → Matrix.SymmFrobenius P} {X₀ : Matrix.SymmFrobenius P}
    {t : α → P → ℝ} {t₀ : P → ℝ}
    (hX : Tendsto X l (𝓝 X₀)) (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun a ↦ t a ⬝ᵥ ((X a).toMatrix *ᵥ t a)) l (𝓝 (t₀ ⬝ᵥ (X₀.toMatrix *ᵥ t₀))) := by
  have hcont : Continuous (fun p : Matrix P P ℝ × (P → ℝ) ↦
      ∑ i : P, p.2 i * ∑ j : P, p.1 i j * p.2 j) := by fun_prop
  have hq := hcont.tendsto (X₀.toMatrix, t₀)
  rw [nhds_prod_eq] at hq
  exact hq.comp (((Matrix.SymmFrobenius.continuous_toMatrix.tendsto X₀).comp hX).prodMk ht)

private lemma filter_mem_nhdsGE_iff_exists_Icc (p : ℝ → Prop) :
    (∀ᶠ ε in 𝓝[≥] (0 : ℝ), p ε) ↔ ∃ ε₀ > 0, ∀ ε ∈ Set.Icc (0 : ℝ) ε₀, p ε := by
  rw [Filter.Eventually, mem_nhdsGE_iff_exists_Icc_subset]
  exact ⟨fun ⟨ε₀, hε₀, hsub⟩ ↦ ⟨ε₀, hε₀, fun ε hε ↦ hsub hε⟩,
    fun ⟨ε₀, hε₀, hsub⟩ ↦ ⟨ε₀, hε₀, fun ε hε ↦ hsub ε hε⟩⟩

/-- **Theorem 4.2**: suppose $(X^0, U^0) \in \mathbb{C}(\mathcal{COP}(p))$
has $T_a(X^0) \ne \emptyset$ and satisfies Assumptions j)–jjj), with $U^0 = \sum_{s \in S} U^0(s)$
and $U^0(s) \in \mathcal{F}(s)$. If $X(\varepsilon) \in \mathbb{S}(p)$ and
$W(s, \varepsilon) \in \mathbb{S}(p(s))$ ($s \in S$) satisfy $X(\varepsilon) \to X^0$,
$W(s, \varepsilon) \to \mathcal{A}(U^0(s), s)$ as $\varepsilon \to 0^+$, and
$\mathcal{A}(X(\varepsilon), s) W(s, \varepsilon) + W(s, \varepsilon) \mathcal{A}(X(\varepsilon), s)
= 0$ for all $s \in S$ and small $\varepsilon \ge 0$, then there exists $\varepsilon_0 > 0$ such
that for all $\varepsilon \in [0, \varepsilon_0]$, $X(\varepsilon) \in \mathcal{COP}(p)$,
$W(s, \varepsilon) \in \mathcal{CP}(p(s))$ for all $s \in S$,
$U(\varepsilon) := \sum_{s \in S} \mathcal{B}(W(s, \varepsilon), s) \in \mathcal{CP}(p)$,
$X(\varepsilon) \bullet U(\varepsilon) = 0$, and $(X(\varepsilon), U(\varepsilon)) \in
\mathbb{C}(\mathcal{COP}(p))$. -/
theorem theorem_PP4Z {P ι σ : Type*} [Fintype P] [LinearOrder ι]
    {X₀ U₀ : Matrix.SymmFrobenius P}
    (hne : (normZeroSet X₀).Nonempty) {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) (hdual : IsDualStrictlyComplementary X₀ U₀)
    (hind : IsFaceSpanIndependent τ S J_part)
    (hexact : IsExactZeroAnnihilator X₀ τ S J_part)
    {U₀_part : σ → Matrix.SymmFrobenius P}
    (hUp_face : ∀ s ∈ S, U₀_part s ∈ faceCpCone τ J_part s)
    (hU₀_eq : U₀ = ∑ s ∈ S, U₀_part s)
    {X : ℝ → Matrix.SymmFrobenius P}
    {W : ∀ s : σ, ℝ → Matrix.SymmFrobenius ↥(activeSupport τ J_part s)}
    (hX : Tendsto X (𝓝[≥] (0 : ℝ)) (𝓝 X₀))
    (hW : ∀ s ∈ S, Tendsto (W s) (𝓝[≥] (0 : ℝ))
      (𝓝 (principalSubmatrix (activeSupport τ J_part s) (U₀_part s))))
    (hanti : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), ∀ s ∈ S,
      (principalSubmatrix (activeSupport τ J_part s) (X ε)).toMatrix * (W s ε).toMatrix +
      (W s ε).toMatrix * (principalSubmatrix (activeSupport τ J_part s) (X ε)).toMatrix = 0) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Icc (0 : ℝ) ε₀,
      X ε ∈ copositiveCone P ∧
      (∀ s ∈ S, W s ε ∈ cpCone ↥(activeSupport τ J_part s)) ∧
      (∑ s ∈ S, zeroExtendSubmatrix (activeSupport τ J_part s) (W s ε)) ∈ cpCone P ∧
      inner ℝ (X ε) (∑ s ∈ S, zeroExtendSubmatrix (activeSupport τ J_part s) (W s ε)) = 0 ∧
      (X ε, ∑ s ∈ S, zeroExtendSubmatrix (activeSupport τ J_part s) (W s ε)) ∈
        copositiveComplementaritySet P := by
  classical
  have hX₀ : X₀ ∈ copositiveCone P := hdual.mem_copositiveComplementaritySet.1
  have hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀ := fun j hj ↦ hJ.mem_normZeroSet hj
  obtain ⟨U₀_can, _, _, hcan_uniq, hPA_ii_iii⟩ := proposition_P_A hX₀ hne hJ hmax hdual hind
  have hUp_eq_can : ∀ s ∈ S, U₀_part s = U₀_can s := fun s hs ↦
    hcan_uniq U₀_part hUp_face hU₀_eq s hs
  obtain ⟨ε₁, hε₁_pos, hanti_Icc⟩ := (filter_mem_nhdsGE_iff_exists_Icc _).mp hanti
  choose ε_int hε_int_pos hε_int_mem using fun s : ↥S ↦ by
    obtain ⟨-, -, -, hsum_int⟩ := hPA_ii_iii s.1 s.2
    rw [← hUp_eq_can s.1 s.2] at hsum_int
    have hX_s_lim :=
      ((principalSubmatrix (activeSupport τ J_part s.1)).toContinuousLinearMap.continuous.tendsto
        _).comp hX
    exact (filter_mem_nhdsGE_iff_exists_Icc _).mp
      ((hX_s_lim.add (hW s.1 s.2)).eventually (isOpen_interior.mem_nhds hsum_int))
  let ε₂ : ℝ := min ε₁ (S.attach.inf' (Finset.attach_nonempty_iff.mpr hmax.1.1) ε_int)
  have hε₂_pos : 0 < ε₂ := lt_min hε₁_pos ((Finset.lt_inf'_iff _).mpr fun s _ ↦ hε_int_pos s)
  have hblock_psd : ∀ ε ∈ Set.Icc (0 : ℝ) ε₂, ∀ s ∈ S,
      principalSubmatrix (activeSupport τ J_part s) (X ε) ∈
        ProperCone.psdCone ↥(activeSupport τ J_part s) ∧
      W s ε ∈ ProperCone.psdCone ↥(activeSupport τ J_part s) ∧
      (W s ε).toMatrix * (principalSubmatrix (activeSupport τ J_part s) (X ε)).toMatrix = 0 ∧
      (principalSubmatrix (activeSupport τ J_part s) (X ε)).toMatrix * (W s ε).toMatrix = 0 :=
    fun ε hε s hs ↦ mem_psdCone_and_mul_eq_zero_of_anticomm_of_add_mem_interior
      (by rw [add_comm]; exact hanti_Icc ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ s hs)
      (hε_int_mem ⟨s, hs⟩ ε ⟨hε.1, hε.2.trans ((min_le_right _ _).trans
        (Finset.inf'_le ε_int (Finset.mem_attach S ⟨s, hs⟩)))⟩)
  have hex_cp_s : ∀ s : ↥S, ∃ ε_s > 0, ε_s ≤ ε₂ ∧
      ∀ ε ∈ Set.Icc (0 : ℝ) ε_s, W s.1 ε ∈ cpCone ↥(activeSupport τ J_part s.1) := fun s ↦ by
    obtain ⟨⟨n₀, M₀, hn₀, hW₀_fac, hM₀_pos⟩, -, -, -⟩ := hPA_ii_iii s.1 s.2
    rw [← hUp_eq_can s.1 s.2] at hW₀_fac
    obtain ⟨ε_s, hε_s_pos, hε_s_le, M_s, -, hM_s⟩ := proposition_P_F hn₀ hW₀_fac hM₀_pos
      (hW s.1 s.2) hε₂_pos (fun ε hε ↦ (hblock_psd ε hε s.1 s.2).2.1)
    exact ⟨ε_s, hε_s_pos, hε_s_le, fun ε hε ↦
      mem_cpCone_iff_isCompletelyPositiveMatrix.mpr <| Matrix.isCompletelyPositiveMatrix_iff.mpr
        ⟨max n₀ (Fintype.card ↥(activeSupport τ J_part s.1)), M_s ε,
          fun k j ↦ ((hM_s ε hε).2 k j).le, (hM_s ε hε).1⟩⟩
  choose ε_cp hε_cp_pos hε_cp_le hW_cp using hex_cp_s
  let ε₃ : ℝ := S.attach.inf' (Finset.attach_nonempty_iff.mpr hmax.1.1) ε_cp
  have hε₃_pos : 0 < ε₃ := (Finset.lt_inf'_iff _).mpr fun s _ ↦ hε_cp_pos s
  have hε₃_le₂ : ε₃ ≤ ε₂ :=
    (Finset.inf'_le ε_cp (Finset.mem_attach S ⟨hmax.1.1.choose, hmax.1.1.choose_spec⟩)).trans
      (hε_cp_le _)
  have hex_cop : ∃ ε₀ > 0, ε₀ ≤ ε₃ ∧ ∀ ε ∈ Set.Icc (0 : ℝ) ε₀, X ε ∈ copositiveCone P := by
    by_contra! hno
    choose εn hεn_mem hnot_cop using fun n : ℕ ↦
      hno (min ε₃ (1 / ((n : ℝ) + 1))) (by positivity) (min_le_left _ _)
    have hεn_lim : Tendsto εn atTop (𝓝[≥] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨squeeze_zero (fun n ↦ (hεn_mem n).1) (fun n ↦ (hεn_mem n).2.trans (min_le_right _ _))
        ?_, Eventually.of_forall fun n ↦ (hεn_mem n).1⟩
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hex_tn : ∀ n : ℕ, ∃ t ∈ Optimization.piStdSimplex P,
        t ⬝ᵥ ((X (εn n)).toMatrix *ᵥ t) < 0 := fun n ↦ by
      by_contra! hpos
      exact hnot_cop n (mem_copositiveCone_iff_piStdSimplex.mpr hpos)
    choose tn htn_simp htn_neg using hex_tn
    obtain ⟨tStar, htStar_simp, φ, hφ_strict, ht_lim⟩ :=
      (Optimization.isCompact_piStdSimplex).tendsto_subseq htn_simp
    have hX_lim := hX.comp (hεn_lim.comp hφ_strict.tendsto_atTop)
    have htStar_zero : tStar ∈ normZeroSet X₀ := ⟨htStar_simp, le_antisymm
      (le_of_tendsto (tendsto_quadForm_of_tendsto hX_lim ht_lim)
        (Eventually.of_forall fun n ↦ (htn_neg (φ n)).le)) (hX₀ tStar htStar_simp.1)⟩
    rw [normZeroSet_eq_biUnion_normZeroFace hX₀ hJ hmax, Set.mem_iUnion₂] at htStar_zero
    obtain ⟨s, hs, htStar_face⟩ := htStar_zero
    let P_s := activeSupport τ J_part s
    obtain ⟨μ_s, hμ_pos, hμ_le⟩ : ∃ μ_s > 0, ∀ k ∉ P_s, μ_s ≤ (X₀.toMatrix *ᵥ tStar) k := by
      let P_out : Finset P := Finset.univ.filter fun k ↦ k ∉ P_s
      by_cases hP_out : P_out.Nonempty
      · obtain ⟨α, hα_nn, hα_sum, hα_eq⟩ := mem_convexHull_image_finset_iff.mp htStar_face
        obtain ⟨j₀, hj₀, hαj₀⟩ : ∃ j₀ ∈ J_part s, 0 < α j₀ := by
          by_contra! hle
          have h0 : ∑ j ∈ J_part s, α j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ le_antisymm (hle j hj) (hα_nn j hj)
          linarith
        refine ⟨P_out.inf' hP_out (fun k ↦ (X₀.toMatrix *ᵥ tStar) k),
          (Finset.lt_inf'_iff hP_out).mpr fun k hk ↦ ?_,
          fun k hk ↦ Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)⟩
        rw [← hα_eq, Matrix.mulVec_sum, Finset.sum_apply]
        refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨j₀, hj₀, ?_⟩
        · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (hα_nn j hj)
            (mulVec_nonneg_of_mem_copositiveCone_of_quadForm_eq_zero hX₀
              (hτ j (hmax.1.part_subset hs hj)).1.1 (hτ j (hmax.1.part_subset hs hj)).2 k)
        · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          exact mul_pos hαj₀
            (nu_pos_of_isExactZeroAnnihilator hX₀ hτ hmax.1 hexact hs hj₀
              (Finset.mem_filter.mp hk).2)
      · exact ⟨1, zero_lt_one, fun k hk ↦
          False.elim (hP_out ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)⟩
    let t_star : ℕ → P → ℝ := fun n k ↦ if k ∈ P_s then tn (φ n) k else 0
    let t_out : ℕ → P → ℝ := fun n k ↦ if k ∈ P_s then 0 else tn (φ n) k
    let Δt_star : ℕ → P → ℝ := fun n ↦ t_star n - tStar
    let ΔX : ℕ → Matrix.SymmFrobenius P := fun n ↦ X (εn (φ n)) - X₀
    have ht_split : ∀ n, tn (φ n) = t_star n + t_out n := fun n ↦ by
      ext k; by_cases hk : k ∈ P_s <;> simp [t_star, t_out, hk]
    have ht_star_lim : Tendsto t_star atTop (𝓝 tStar) := tendsto_pi_nhds.mpr fun k ↦ by
      by_cases hk : k ∈ P_s
      · have hcomp : Tendsto (fun n ↦ tn (φ n) k) atTop (𝓝 (tStar k)) :=
          ((continuous_apply k).tendsto tStar).comp ht_lim
        simpa only [t_star, hk, ↓reduceIte] using hcomp
      · simp [t_star, hk, apply_eq_zero_of_mem_normZeroFace_of_notMem_activeSupport htStar_face hk]
    have ht_out_lim : Tendsto t_out atTop (𝓝 0) := tendsto_pi_nhds.mpr fun k ↦ by
      by_cases hk : k ∈ P_s
      · simp [t_out, hk]
      · have hcomp : Tendsto (fun n ↦ tn (φ n) k) atTop (𝓝 (0 : ℝ)) := by
          rw [← apply_eq_zero_of_mem_normZeroFace_of_notMem_activeSupport htStar_face hk]
          exact ((continuous_apply k).tendsto tStar).comp ht_lim
        simpa only [t_out, hk, ↓reduceIte, Pi.zero_apply] using hcomp
    have hl1_Δt_lim : Tendsto (fun n ↦ l1Norm (Δt_star n)) atTop (𝓝 0) := by
      have hsub : Tendsto Δt_star atTop (𝓝 0) := by
        simpa only [Δt_star, sub_self] using ht_star_lim.sub (tendsto_const_nhds (x := tStar))
      simpa only [Function.comp_def, l1Norm_zero] using
        (continuous_l1Norm (P := P)).tendsto 0 |>.comp hsub
    have hl1_tout_lim : Tendsto (fun n ↦ l1Norm (t_out n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, l1Norm_zero] using
        (continuous_l1Norm (P := P)).tendsto 0 |>.comp ht_out_lim
    have hΔX_lim : Tendsto ΔX atTop (𝓝 0) := by
      have hsub := hX_lim.sub (tendsto_const_nhds (x := X₀))
      simpa only [ΔX, sub_self, Function.comp_apply] using hsub
    have hl1_tstar_le : ∀ n : ℕ, l1Norm (t_star n) ≤ 1 := fun n ↦ by
      rw [l1Norm_eq_sum_of_nonneg (fun k ↦ by
        dsimp only [t_star]; split_ifs <;> [exact (htn_simp (φ n)).1 k; exact le_rfl])]
      exact (Finset.sum_le_sum fun k _ ↦ by
        dsimp only [t_star]; split_ifs <;> [exact le_rfl; exact (htn_simp (φ n)).1 k]).trans_eq
        (htn_simp (φ n)).2
    have hcomb : Tendsto (fun n ↦
        2 * ‖X₀‖ * l1Norm (Δt_star n) + 2 * ‖ΔX n‖ + (‖X₀‖ + 1) * l1Norm (t_out n))
        atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := 2 * ‖X₀‖)).mul hl1_Δt_lim).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_zero_iff_norm_tendsto_zero.mp hΔX_lim))).add
        ((tendsto_const_nhds (x := ‖X₀‖ + 1)).mul hl1_tout_lim)
    obtain ⟨n, hn_small, hn_ΔX⟩ :=
      ((hcomb.eventually (Iic_mem_nhds (by linarith))).and
        ((tendsto_zero_iff_norm_tendsto_zero.mp hΔX_lim).eventually
          (Iic_mem_nhds zero_lt_one))).exists
    have hX_norm : ‖X (εn (φ n))‖ ≤ ‖X₀‖ + 1 := by
      rw [show X (εn (φ n)) = X₀ + ΔX n by simp [ΔX]]
      exact (norm_add_le X₀ (ΔX n)).trans (by linarith)
    have hstar_nn : 0 ≤ t_star n ⬝ᵥ ((X (εn (φ n))).toMatrix *ᵥ t_star n) := by
      let v : ↥P_s → ℝ := fun k ↦ tn (φ n) k.1
      have hfun : (fun k ↦ if _ : k ∈ P_s then tn (φ n) k else 0) = t_star n := by
        ext k; by_cases hk : k ∈ P_s <;> simp [t_star, hk]
      have hquad : t_star n ⬝ᵥ ((X (εn (φ n))).toMatrix *ᵥ t_star n) =
          v ⬝ᵥ ((principalSubmatrix P_s (X (εn (φ n)))).toMatrix *ᵥ v) := by
        rw [← hfun]
        exact (dotProduct_mulVec_principalSubmatrix P_s (X (εn (φ n))) v).symm
      rw [hquad]
      have hpsd := ProperCone.mem_psdCone_iff.mp (hblock_psd (εn (φ n))
        ⟨(hεn_mem (φ n)).1, ((hεn_mem (φ n)).2.trans (min_le_left _ _)).trans hε₃_le₂⟩ s hs).1
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
    have hout_lb : μ_s * l1Norm (t_out n) ≤ t_out n ⬝ᵥ (X₀.toMatrix *ᵥ tStar) := by
      rw [l1Norm_eq_sum_of_nonneg (fun k ↦ by
        dsimp only [t_out]; split_ifs <;> [exact le_rfl; exact (htn_simp (φ n)).1 k]),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hk : k ∈ P_s
      · simp [t_out, hk]
      · simp only [t_out, hk, ↓reduceIte]; rw [mul_comm μ_s]
        exact mul_le_mul_of_nonneg_left (hμ_le k hk) ((htn_simp (φ n)).1 k)
    have hcross_Δt := abs_dotProduct_mulVec_le_norm_mul_l1Norm X₀ (t_out n) (Δt_star n)
    have hcross_ΔX : |t_out n ⬝ᵥ ((ΔX n).toMatrix *ᵥ t_star n)| ≤ ‖ΔX n‖ * l1Norm (t_out n) :=
      (abs_dotProduct_mulVec_le_norm_mul_l1Norm (ΔX n) (t_out n) (t_star n)).trans
        (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left (hl1_tstar_le n)
          (mul_nonneg (norm_nonneg _) (l1Norm_nonneg _))))
    have hout_quad : |t_out n ⬝ᵥ ((X (εn (φ n))).toMatrix *ᵥ t_out n)| ≤
        (‖X₀‖ + 1) * l1Norm (t_out n) * l1Norm (t_out n) :=
      (abs_dotProduct_mulVec_le_norm_mul_l1Norm (X (εn (φ n))) (t_out n) (t_out n)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hX_norm (l1Norm_nonneg _)) (l1Norm_nonneg _))
    have hexpand : tn (φ n) ⬝ᵥ ((X (εn (φ n))).toMatrix *ᵥ tn (φ n)) =
        t_star n ⬝ᵥ ((X (εn (φ n))).toMatrix *ᵥ t_star n) +
        2 * (t_out n ⬝ᵥ (X₀.toMatrix *ᵥ tStar)) +
        2 * (t_out n ⬝ᵥ (X₀.toMatrix *ᵥ Δt_star n)) +
        2 * (t_out n ⬝ᵥ ((ΔX n).toMatrix *ᵥ t_star n)) +
        t_out n ⬝ᵥ ((X (εn (φ n))).toMatrix *ᵥ t_out n) := by
      have hsymm_cross : t_star n ⬝ᵥ ((X (εn (φ n))).toMatrix *ᵥ t_out n) =
          t_out n ⬝ᵥ ((X (εn (φ n))).toMatrix *ᵥ t_star n) :=
        (X (εn (φ n))).isSymm_toMatrix.dotProduct_mulVec_comm
      have hcross_split : t_out n ⬝ᵥ ((X (εn (φ n))).toMatrix *ᵥ t_star n) =
          t_out n ⬝ᵥ (X₀.toMatrix *ᵥ tStar) +
          t_out n ⬝ᵥ (X₀.toMatrix *ᵥ Δt_star n) +
          t_out n ⬝ᵥ ((ΔX n).toMatrix *ᵥ t_star n) := by
        rw [show X (εn (φ n)) = X₀ + ΔX n by simp [ΔX], map_add, Matrix.add_mulVec, dotProduct_add,
          show t_star n = tStar + Δt_star n by simp [Δt_star], Matrix.mulVec_add, dotProduct_add]
      rw [ht_split n, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        hsymm_cross, hcross_split]
      ring
    have hnonneg_tot : 0 ≤ tn (φ n) ⬝ᵥ ((X (εn (φ n))).toMatrix *ᵥ tn (φ n)) := by
      rw [hexpand]
      have h1 := (abs_le.mp hcross_Δt).1; have h2 := (abs_le.mp hcross_ΔX).1
      have h3 := (abs_le.mp hout_quad).1
      have hrem : 0 ≤ l1Norm (t_out n) *
          (2 * μ_s - (2 * ‖X₀‖ * l1Norm (Δt_star n) + 2 * ‖ΔX n‖ +
            (‖X₀‖ + 1) * l1Norm (t_out n))) := mul_nonneg (l1Norm_nonneg _) (by linarith)
      linarith
    exact (htn_neg (φ n)).not_ge hnonneg_tot
  obtain ⟨ε₀, hε₀_pos, hε₀_le₃, hX_cop⟩ := hex_cop
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  have hε_in3 : ε ∈ Set.Icc (0 : ℝ) ε₃ := ⟨hε.1, hε.2.trans hε₀_le₃⟩
  have hW_mem_cp : ∀ s ∈ S, W s ε ∈ cpCone ↥(activeSupport τ J_part s) := fun s hs ↦
    hW_cp ⟨s, hs⟩ ε ⟨hε_in3.1, hε_in3.2.trans (Finset.inf'_le ε_cp (Finset.mem_attach S ⟨s, hs⟩))⟩
  have hU_mem_cp : (∑ s ∈ S, zeroExtendSubmatrix (activeSupport τ J_part s) (W s ε)) ∈ cpCone P :=
    Submodule.sum_mem (cpCone P).toPointedCone fun s hs ↦
      zeroExtendSubmatrix_mem_cpCone _ (hW_mem_cp s hs)
  have hinner_zero :
      inner ℝ (X ε) (∑ s ∈ S, zeroExtendSubmatrix (activeSupport τ J_part s) (W s ε)) = 0 := by
    rw [inner_sum]
    exact Finset.sum_eq_zero fun s hs ↦ by
      rw [inner_zeroExtendSubmatrix_left, Matrix.SymmFrobenius.inner_eq_trace_mul,
        (hblock_psd ε ⟨hε_in3.1, hε_in3.2.trans hε₃_le₂⟩ s hs).2.2.2, Matrix.trace_zero]
  exact ⟨hX_cop ε hε, hW_mem_cp, hU_mem_cp, hinner_zero,
    mem_copositiveComplementaritySet_iff.mpr ⟨hX_cop ε hε, hU_mem_cp, hinner_zero⟩⟩

end TheoremPP4Z

/-! ### 2. Theorem 4.3 and the interior case $T_a(X^0) = \emptyset$ -/

section TheoremPP3AndInterior

private lemma mul_eq_zero_of_posSemidef_of_anticomm {Q : Type*} [Fintype Q]
    {A B : Matrix Q Q ℝ} (hA : A.PosSemidef) (hAB : A * B + B * A = 0) :
    A * B = 0 := by
  classical
  have hAh : A.IsHermitian := hA.isHermitian
  have heig_nn : ∀ i, 0 ≤ hAh.eigenvalues i :=
    Pi.le_def.mp (hAh.posSemidef_iff_eigenvalues_nonneg.mp hA)
  have hvec : ∀ i, (A * B) *ᵥ ⇑(hAh.eigenvectorBasis i) = 0 := by
    intro i
    set v : Q → ℝ := ⇑(hAh.eigenvectorBasis i)
    set μ : ℝ := hAh.eigenvalues i
    have hv_eig : A *ᵥ v = μ • v := hAh.mulVec_eigenvectorBasis i
    have h0 : A *ᵥ (B *ᵥ v) + μ • (B *ᵥ v) = 0 := by
      have h := congrArg (· *ᵥ v) hAB
      rwa [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv_eig,
        Matrix.mulVec_smul, Matrix.zero_mulVec] at h
    have h1 : A *ᵥ (B *ᵥ v) = -(μ • (B *ᵥ v)) := eq_neg_of_add_eq_zero_left h0
    rcases eq_or_lt_of_le (heig_nn i) with hμ0 | hμpos
    · rw [← Matrix.mulVec_mulVec, h1, show μ = 0 from hμ0.symm, zero_smul, neg_zero]
    · have hnn : 0 ≤ (B *ᵥ v) ⬝ᵥ (A *ᵥ (B *ᵥ v)) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (B *ᵥ v)
      rw [h1, dotProduct_neg, dotProduct_smul, smul_eq_mul] at hnn
      have hself_nn : 0 ≤ (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
        simpa only [star_trivial] using dotProduct_self_star_nonneg (B *ᵥ v)
      have hdot0 : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = 0 := le_antisymm (by nlinarith) hself_nn
      have hBv0 : B *ᵥ v = 0 := by
        ext k
        exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_self_nonneg ((B *ᵥ v) j)).mp hdot0 k (Finset.mem_univ k))
      rw [← Matrix.mulVec_mulVec, hBv0, Matrix.mulVec_zero]
  let b := hAh.eigenvectorBasis.toBasis
  ext k q
  have hsingle : Pi.single q (1 : ℝ) =
      ∑ i, b.repr (WithLp.toLp 2 (Pi.single q (1 : ℝ))) i • ⇑(hAh.eigenvectorBasis i) := by
    have h1 := congrArg WithLp.ofLp (b.sum_repr (WithLp.toLp 2 (Pi.single q (1 : ℝ)))).symm
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, b, OrthonormalBasis.coe_toBasis] using h1
  have hmul_single : (A * B) *ᵥ Pi.single q (1 : ℝ) = 0 := by
    rw [hsingle, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [Matrix.mulVec_smul, hvec i, smul_zero]
  have hk := congrFun hmul_single k
  simpa only [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
    MulOpposite.op_one, one_smul, Pi.zero_apply, Matrix.zero_apply] using hk

private lemma zeroExtendSubmatrix_mem_span_normZeroFace_of_anticomm {P ι σ : Type*}
    [Fintype P] [LinearOrder ι] {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) (hne : (normZeroSet X₀).Nonempty)
    {J : Finset ι} {τ : ι → P → ℝ} (hJ : IsZeroVertexIndexing X₀ J τ)
    {S : Finset σ} {J_part : σ → Finset ι} (hmax : IsMaximalZeroCover X₀ J τ S J_part)
    {r : ↥S} {W : Matrix.SymmFrobenius ↥(activeSupport τ J_part r.1)}
    (hanti :
      (principalSubmatrix (activeSupport τ J_part r.1) X₀).toMatrix * W.toMatrix +
      W.toMatrix * (principalSubmatrix (activeSupport τ J_part r.1) X₀).toMatrix = 0) :
    zeroExtendSubmatrix (activeSupport τ J_part r.1) W ∈
      Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part r.1) := by
  classical
  let P_r := activeSupport τ J_part r.1
  let Xr := principalSubmatrix P_r X₀
  have hXr_psd : Xr.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp
    (principalSubmatrix_activeSupport_mem_psdCone hX₀ (fun j hj ↦ hJ.mem_normZeroSet hj)
      hmax.1 ((hJ.nonempty_iff hX₀).mpr hne) r.2)
  let τ_r : ↥(J_part r.1) → ↥P_r → ℝ := fun j k ↦ τ j.1 k.1
  have hspan_r :
      Submodule.span ℝ (τ_r '' ((Finset.univ : Finset ↥(J_part r.1)) : Set ↥(J_part r.1))) =
      kerSubspace Xr.toMatrix := by
    rw [Finset.coe_univ, Set.image_univ,
      kerSubspace_principalSubmatrix_activeSupport hX₀ hne hJ hmax r.2]
  obtain ⟨β, hW_eq⟩ := exists_sum_upperPairs_outerSelf_of_span_kerSubspace
    (mul_eq_zero_of_posSemidef_of_anticomm hXr_psd hanti) hspan_r
  rw [hW_eq, map_sum]
  refine Submodule.sum_mem _ fun p hp ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hext : zeroExtendSubmatrix P_r
      (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (τ_r p.1 + τ_r p.2))) =
      rankOneSymm (τ p.1.1 + τ p.2.1) := by
    ext k q
    by_cases hk : k ∈ P_r
    · by_cases hq : q ∈ P_r
      · simp [P_r, τ_r, hk, hq, toMatrix_rankOneSymm_apply]
      · have hq1 : q ∉ vecSupp (τ p.1.1) :=
          fun h ↦ hq (vecSupp_subset_activeSupport τ J_part p.1.2 h)
        have hq2 : q ∉ vecSupp (τ p.2.1) :=
          fun h ↦ hq (vecSupp_subset_activeSupport τ J_part p.2.2 h)
        rw [toMatrix_zeroExtendSubmatrix_apply_notMem_right P_r _ k hq]
        simp [toMatrix_rankOneSymm_apply, notMem_vecSupp_iff.mp hq1, notMem_vecSupp_iff.mp hq2]
    · have hk1 : k ∉ vecSupp (τ p.1.1) :=
        fun h ↦ hk (vecSupp_subset_activeSupport τ J_part p.1.2 h)
      have hk2 : k ∉ vecSupp (τ p.2.1) :=
        fun h ↦ hk (vecSupp_subset_activeSupport τ J_part p.2.2 h)
      rw [toMatrix_zeroExtendSubmatrix_apply_notMem_left P_r _ hk q]
      simp [toMatrix_rankOneSymm_apply, notMem_vecSupp_iff.mp hk1, notMem_vecSupp_iff.mp hk2]
  rw [hext, span_rankOneSymm_normZeroFace_eq_span_upperPairs τ J_part r.1 Subset.rfl rfl]
  obtain ⟨-, -, hle⟩ := mem_upperPairs_iff.mp hp
  exact Submodule.subset_span ⟨(p.1.1, p.2.1), Finset.mem_coe.mpr
    (mem_upperPairs_iff.mpr ⟨p.1.2, p.2.2, Subtype.coe_le_coe.mpr hle⟩), rfl⟩

private lemma eq_smul_principalSubmatrix_of_anticomm_sum_eq {P ι σ : Type*}
    [Fintype P] [LinearOrder ι] {X₀ U₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) (hne : (normZeroSet X₀).Nonempty)
    {J : Finset ι} {τ : ι → P → ℝ} (hJ : IsZeroVertexIndexing X₀ J τ)
    {S : Finset σ} {J_part : σ → Finset ι} (hmax : IsMaximalZeroCover X₀ J τ S J_part)
    (hind : IsFaceSpanIndependent τ S J_part)
    {U₀_part : σ → Matrix.SymmFrobenius P}
    (hUp_face : ∀ s ∈ S, U₀_part s ∈ faceCpCone τ J_part s)
    (hU₀_eq : U₀ = ∑ s ∈ S, U₀_part s)
    {WStar : ∀ r : ↥S, Matrix.SymmFrobenius ↥(activeSupport τ J_part r.1)}
    (hanti_star : ∀ r : ↥S,
      (principalSubmatrix (activeSupport τ J_part r.1) X₀).toMatrix * (WStar r).toMatrix +
      (WStar r).toMatrix * (principalSubmatrix (activeSupport τ J_part r.1) X₀).toMatrix = 0)
    {c : ℝ} (hsum_star :
      ∑ r : ↥S, zeroExtendSubmatrix (activeSupport τ J_part r.1) (WStar r) = c • U₀) :
    ∀ r : ↥S, WStar r = c • principalSubmatrix (activeSupport τ J_part r.1) (U₀_part r.1) := by
  let V : ↥S → Submodule ℝ (Matrix.SymmFrobenius P) := fun r ↦
    Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part r.1)
  have hmem2 : ∀ r ∈ (Finset.univ : Finset ↥S),
      zeroExtendSubmatrix (activeSupport τ J_part r.1)
        (c • principalSubmatrix (activeSupport τ J_part r.1) (U₀_part r.1)) ∈ V r := fun r _ ↦ by
    rw [map_smul, zeroExtendSubmatrix_principalSubmatrix_of_mem_faceCpCone (hUp_face r.1 r.2)]
    dsimp only [V]; refine Submodule.smul_mem _ c ?_
    rw [← span_faceCpCone_eq_span_rankOneSymm]; exact Submodule.subset_span (hUp_face r.1 r.2)
  have hsum_eq :
      ∑ r ∈ (Finset.univ : Finset ↥S),
        zeroExtendSubmatrix (activeSupport τ J_part r.1) (WStar r) =
      ∑ r ∈ (Finset.univ : Finset ↥S),
        zeroExtendSubmatrix (activeSupport τ J_part r.1)
          (c • principalSubmatrix (activeSupport τ J_part r.1) (U₀_part r.1)) := by
    rw [hsum_star, hU₀_eq, Finset.smul_sum, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [map_smul, zeroExtendSubmatrix_principalSubmatrix_of_mem_faceCpCone (hUp_face r.1 r.2)]
  have hext_eq := (iSupIndep_iff_finsetSum_eq_imp_eq V).mp hind Finset.univ _ _
    (fun r hr ↦ ⟨zeroExtendSubmatrix_mem_span_normZeroFace_of_anticomm hX₀ hne hJ hmax
      (hanti_star r), hmem2 r hr⟩) hsum_eq
  intro r
  simpa only [principalSubmatrix_zeroExtendSubmatrix] using
    congrArg (principalSubmatrix (activeSupport τ J_part r.1)) (hext_eq r (Finset.mem_univ r))

private lemma anticomm_and_sum_of_tendsto {P ι σ : Type*} [Fintype P]
    {X₀ U₀ : Matrix.SymmFrobenius P} {τ : ι → P → ℝ} {S : Finset σ}
    {J_part : σ → Finset ι} {Xn : ℕ → Matrix.SymmFrobenius P}
    {Wn : ℕ → ∀ r : ↥S, Matrix.SymmFrobenius ↥(activeSupport τ J_part r.1)}
    {WStar : ∀ r : ↥S, Matrix.SymmFrobenius ↥(activeSupport τ J_part r.1)} {c : ℝ}
    (hX : Tendsto Xn atTop (𝓝 X₀))
    (hW : ∀ r : ↥S, Tendsto (fun k ↦ Wn k r) atTop (𝓝 (WStar r)))
    (hanti : ∀ k (r : ↥S),
      (principalSubmatrix (activeSupport τ J_part r.1) (Xn k)).toMatrix * (Wn k r).toMatrix +
      (Wn k r).toMatrix * (principalSubmatrix (activeSupport τ J_part r.1) (Xn k)).toMatrix = 0)
    (hsum : Tendsto (fun k ↦
      ∑ r : ↥S, zeroExtendSubmatrix (activeSupport τ J_part r.1) (Wn k r)) atTop (𝓝 (c • U₀))) :
    (∀ r : ↥S,
      (principalSubmatrix (activeSupport τ J_part r.1) X₀).toMatrix * (WStar r).toMatrix +
      (WStar r).toMatrix * (principalSubmatrix (activeSupport τ J_part r.1) X₀).toMatrix = 0) ∧
    ∑ r : ↥S, zeroExtendSubmatrix (activeSupport τ J_part r.1) (WStar r) = c • U₀ := by
  classical
  refine ⟨fun r ↦ ?_, ?_⟩
  · have hXr_lim := (Matrix.SymmFrobenius.continuous_toMatrix.comp
      (principalSubmatrix
        (activeSupport τ J_part r.1)).toContinuousLinearMap.continuous).tendsto X₀ |>.comp hX
    have hWr_lim := (Matrix.SymmFrobenius.continuous_toMatrix.tendsto _).comp (hW r)
    have hanti_fn :
        (fun k ↦
          (principalSubmatrix (activeSupport τ J_part r.1) (Xn k)).toMatrix * (Wn k r).toMatrix +
          (Wn k r).toMatrix * (principalSubmatrix (activeSupport τ J_part r.1) (Xn k)).toMatrix) =
        fun _ ↦ 0 := funext fun k ↦ hanti k r
    have hconst0 : Tendsto
        (fun _ : ℕ ↦
          (0 : Matrix ↥(activeSupport τ J_part r.1) ↥(activeSupport τ J_part r.1) ℝ))
        atTop (𝓝 0) := tendsto_const_nhds
    rw [← hanti_fn] at hconst0
    exact tendsto_nhds_unique ((hXr_lim.mul hWr_lim).add (hWr_lim.mul hXr_lim)) hconst0
  · have hsum_lim :
        Tendsto (fun k ↦ ∑ r : ↥S, zeroExtendSubmatrix (activeSupport τ J_part r.1) (Wn k r))
          atTop (𝓝 (∑ r : ↥S, zeroExtendSubmatrix (activeSupport τ J_part r.1) (WStar r))) := by
      have hterm : ∀ r : ↥S,
          Tendsto (fun k ↦ zeroExtendSubmatrix (activeSupport τ J_part r.1) (Wn k r))
            atTop (𝓝 (zeroExtendSubmatrix (activeSupport τ J_part r.1) (WStar r))) := fun r ↦
        ((zeroExtendSubmatrix (activeSupport τ J_part r.1)).toContinuousLinearMap.continuous.tendsto
          _).comp (hW r)
      induction (Finset.univ : Finset ↥S) using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm a).add ih
    exact tendsto_nhds_unique hsum_lim hsum

private lemma tendsto_ite_floor {E : Type*} [PseudoMetricSpace E] {u : ℕ → E} {x : E}
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun ε : ℝ ↦ if ε ≤ 0 then x else u (Nat.floor (1 / ε))) (𝓝[≥] (0 : ℝ)) (𝓝 x) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  rw [Metric.tendsto_atTop] at hu
  intro δ hδ
  obtain ⟨N, hN⟩ := hu δ hδ
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun ε hε_nn hε_lt ↦ ?_⟩
  rw [Set.mem_Ici] at hε_nn
  rcases eq_or_lt_of_le hε_nn with rfl | hε_pos
  · simp [hδ]
  · have hnot_le : ¬ (ε ≤ 0) := not_le.mpr hε_pos
    simp only [hnot_le, ↓reduceIte]
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_lt
    refine hN (Nat.floor (1 / ε)) ((Nat.le_floor_iff (by positivity)).mpr ?_)
    have hlt1 : ε * ((N : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity)).mp hε_lt
    have h1 : (N : ℝ) + 1 ≤ 1 / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
    linarith

/-- **Theorem 4.3**: for a pair $(X^0, U^0) \in \mathbb{C}(\mathcal{COP}(p))$
with $T_a(X^0) \ne \emptyset$ satisfying Assumptions j)–jjj), there exists $\varepsilon_0 > 0$
such that for all $(X, U) \in \mathbb{S}(p) \times \mathbb{S}(p)$ with
$\mathrm{dist}((X, U), (X^0, U^0)) \le \varepsilon_0$, $(X, U) \in \mathbb{C}(\mathcal{COP}(p))$
holds if and only if there exist symmetric block matrices $W(s) \in \mathbb{S}(p(s))$ ($s \in S$)
satisfying $\mathcal{A}(X, s) W(s) + W(s) \mathcal{A}(X, s) = 0$ for all $s \in S$ and
$U = \sum_{s \in S} \mathcal{B}(W(s), s)$. -/
theorem theorem_PP3 {P ι σ : Type*} [Fintype P] [LinearOrder ι]
    {X₀ U₀ : Matrix.SymmFrobenius P} (hXU₀ : (X₀, U₀) ∈ copositiveComplementaritySet P)
    (hne : (normZeroSet X₀).Nonempty) {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) (hdual : IsDualStrictlyComplementary X₀ U₀)
    (hind : IsFaceSpanIndependent τ S J_part)
    (hexact : IsExactZeroAnnihilator X₀ τ S J_part) :
    ∃ ε₀ > 0, ∀ X U : Matrix.SymmFrobenius P,
      dist (X, U) (X₀, U₀) ≤ ε₀ →
      ((X, U) ∈ copositiveComplementaritySet P ↔
        ∃ W : ∀ s : σ, Matrix.SymmFrobenius ↥(activeSupport τ J_part s),
          (∀ s ∈ S,
            (principalSubmatrix (activeSupport τ J_part s) X).toMatrix * (W s).toMatrix +
            (W s).toMatrix * (principalSubmatrix (activeSupport τ J_part s) X).toMatrix = 0) ∧
          U = ∑ s ∈ S, zeroExtendSubmatrix (activeSupport τ J_part s) (W s)) := by
  classical
  obtain ⟨ε₁, hε₁_pos, hnec⟩ := theorem_PP3Z_nhds hXU₀ hne hJ hmax hdual hind hexact
  suffices hsuff : ∃ ε₂ > 0, ∀ X U : Matrix.SymmFrobenius P,
      dist (X, U) (X₀, U₀) ≤ ε₂ →
      (∃ W : ∀ s : σ, Matrix.SymmFrobenius ↥(activeSupport τ J_part s),
        (∀ s ∈ S,
          (principalSubmatrix (activeSupport τ J_part s) X).toMatrix * (W s).toMatrix +
          (W s).toMatrix * (principalSubmatrix (activeSupport τ J_part s) X).toMatrix = 0) ∧
        U = ∑ s ∈ S, zeroExtendSubmatrix (activeSupport τ J_part s) (W s)) →
      (X, U) ∈ copositiveComplementaritySet P by
    obtain ⟨ε₂, hε₂_pos, hsuff⟩ := hsuff
    exact ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun X U hdist ↦
      ⟨hnec X U (hdist.trans (min_le_left _ _)), hsuff X U (hdist.trans (min_le_right _ _))⟩⟩
  by_contra! hno
  choose Xn Un hdist_n hexW_n hnot_comp using fun n : ℕ ↦
    hno (1 / ((n : ℝ) + 1)) (by positivity)
  choose Wn hanti_n hU_n using hexW_n
  have hX₀ : X₀ ∈ copositiveCone P := hXU₀.1
  have hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀ := fun j hj ↦ hJ.mem_normZeroSet hj
  obtain ⟨U₀_part, hUp_face, hU₀_eq, -, -⟩ := proposition_P_A hX₀ hne hJ hmax hdual hind
  have hpair_lim : Tendsto (fun n ↦ (Xn n, Un n)) atTop (𝓝 (X₀, U₀)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) hdist_n ?_
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hXn_lim : Tendsto Xn atTop (𝓝 X₀) := (continuous_fst.tendsto _).comp hpair_lim
  have hUn_lim : Tendsto Un atTop (𝓝 U₀) := (continuous_snd.tendsto _).comp hpair_lim
  have hSne : (S.attach : Finset ↥S).Nonempty := Finset.attach_nonempty_iff.mpr hmax.1.1
  have hWn_lim : ∀ s ∈ S, Tendsto (fun n ↦ Wn n s) atTop
      (𝓝 (principalSubmatrix (activeSupport τ J_part s) (U₀_part s))) := by
    intro s hs
    rw [Metric.tendsto_atTop]
    by_contra! hnot_lim
    obtain ⟨δ, hδ_pos, hfreq⟩ := hnot_lim
    choose φ hφ_ge hφ_far using hfreq
    let ψ₀ : ℕ → ℕ := Nat.rec 0 (fun _ acc ↦ φ acc + 1)
    have hsub_strict : StrictMono (fun k ↦ φ (ψ₀ k)) := strictMono_nat_of_lt_succ fun k ↦
      hφ_ge (ψ₀ (k + 1))
    let sub : ℕ → ℕ := fun k ↦ φ (ψ₀ k)
    have hXsub_lim := hXn_lim.comp hsub_strict.tendsto_atTop
    have hUsub_lim := hUn_lim.comp hsub_strict.tendsto_atTop
    let Mn : ℕ → ℝ := fun k ↦ S.attach.sup' hSne (fun r ↦ ‖Wn (sub k) r.1‖)
    have hMn_nn : ∀ k, 0 ≤ Mn k := fun k ↦
      (norm_nonneg _).trans (Finset.le_sup' (fun r : ↥S ↦ ‖Wn (sub k) r.1‖) hSne.choose_spec)
    by_cases hbdd : BddAbove (Set.range Mn)
    · obtain ⟨B, hB⟩ := hbdd
      have hcomp_box : IsCompact
          (Set.univ.pi fun r : ↥S ↦
            Metric.closedBall (0 : Matrix.SymmFrobenius ↥(activeSupport τ J_part r.1)) (max B 0)) :=
        isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
      obtain ⟨WStar, -, ψ, hψ_strict, hWStar_lim⟩ := hcomp_box.tendsto_subseq fun k r _ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (Finset.le_sup' (fun q : ↥S ↦ ‖Wn (sub k) q.1‖) (Finset.mem_attach S r)).trans
          ((hB ⟨k, rfl⟩).trans (le_max_left B 0))
      have hW_r_lim : ∀ r : ↥S, Tendsto (fun k ↦ Wn (sub (ψ k)) r.1) atTop (𝓝 (WStar r)) :=
        fun r ↦ tendsto_pi_nhds.mp hWStar_lim r
      have hsum_seq : Tendsto (fun k ↦
          ∑ r : ↥S, zeroExtendSubmatrix (activeSupport τ J_part r.1) (Wn (sub (ψ k)) r.1))
          atTop (𝓝 ((1 : ℝ) • U₀)) := by
        have hrew : ∀ k, (∑ r : ↥S, zeroExtendSubmatrix (activeSupport τ J_part r.1)
            (Wn (sub (ψ k)) r.1)) = Un (sub (ψ k)) := fun k ↦ by
          rw [Finset.sum_coe_sort S
            (fun r ↦ zeroExtendSubmatrix (activeSupport τ J_part r) (Wn (sub (ψ k)) r))]
          exact (hU_n (sub (ψ k))).symm
        simp_rw [hrew, one_smul]; exact hUsub_lim.comp hψ_strict.tendsto_atTop
      obtain ⟨hanti_star, hsum_star⟩ := anticomm_and_sum_of_tendsto
        (hXsub_lim.comp hψ_strict.tendsto_atTop) hW_r_lim
        (fun k r ↦ hanti_n (sub (ψ k)) r.1 r.2) hsum_seq
      have hWStar_eq := eq_smul_principalSubmatrix_of_anticomm_sum_eq
        hX₀ hne hJ hmax hind hUp_face hU₀_eq hanti_star hsum_star ⟨s, hs⟩
      rw [one_smul] at hWStar_eq
      have hdist_lim : Tendsto (fun k ↦ dist (Wn (sub (ψ k)) s)
          (principalSubmatrix (activeSupport τ J_part s) (U₀_part s))) atTop (𝓝 0) := by
        rw [← hWStar_eq, ← tendsto_iff_dist_tendsto_zero]; exact hW_r_lim ⟨s, hs⟩
      obtain ⟨k, hk⟩ := (hdist_lim.eventually (Iio_mem_nhds hδ_pos)).exists
      exact (hφ_far (ψ₀ (ψ k))).not_gt hk
    · rw [not_bddAbove_iff] at hbdd
      have hex_next : ∀ prev : ℕ × ℕ, ∃ m : ℕ, prev.2 < m ∧ (prev.1 : ℝ) + 2 < Mn m := fun prev ↦ by
        obtain ⟨_, ⟨m, rfl⟩, hy⟩ := hbdd (max ((prev.1 : ℝ) + 2)
          ((Finset.range (prev.2 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ Mn))
        refine ⟨m, ?_, (le_max_left _ _).trans_lt hy⟩
        by_contra! hm_le
        exact hy.not_ge ((Finset.le_sup' Mn (Finset.mem_range.mpr
          (Nat.lt_succ_of_le hm_le))).trans (le_max_right _ _))
      choose next hnext_gt hnext_Mn using hex_next
      have hm0 : ∃ m : ℕ, 1 < Mn m := by
        obtain ⟨_, ⟨m, rfl⟩, hy⟩ := hbdd 1
        exact ⟨m, hy⟩
      let pair : ℕ → ℕ × ℕ := Nat.rec (0, hm0.choose) fun k acc ↦ (k + 1, next acc)
      have hpair_fst : ∀ k, (pair k).1 = k := fun k ↦ by induction k <;> rfl
      let θ : ℕ → ℕ := fun k ↦ (pair k).2
      have hθ_strict : StrictMono θ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (pair k)
      have hθ_gt : ∀ k : ℕ, (k : ℝ) + 1 < Mn (θ k) := fun k ↦ by
        cases k with
        | zero => simpa [θ, pair] using hm0.choose_spec
        | succ k =>
          have h := hnext_Mn (pair k); rw [hpair_fst k] at h; push_cast at h ⊢; linarith
      have hMn_pos : ∀ k, 0 < Mn (θ k) := fun k ↦ by
        linarith [hθ_gt k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hMn_inv_lim : Tendsto (fun k ↦ (Mn (θ k))⁻¹) atTop (𝓝 0) := by
        refine squeeze_zero (fun k ↦ inv_nonneg.mpr (hMn_nn (θ k)))
          (fun k ↦ (inv_le_inv₀ (hMn_pos k) (by positivity)).mpr (hθ_gt k).le) ?_
        exact tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      let Wtilde_n : ℕ → ∀ r : ↥S, Matrix.SymmFrobenius ↥(activeSupport τ J_part r.1) :=
        fun k r ↦ (Mn (θ k))⁻¹ • Wn (sub (θ k)) r.1
      have hcomp_unit : IsCompact
          (Set.univ.pi fun r : ↥S ↦
            Metric.closedBall (0 : Matrix.SymmFrobenius ↥(activeSupport τ J_part r.1)) 1) :=
        isCompact_univ_pi fun r ↦
          isCompact_closedBall (0 : Matrix.SymmFrobenius ↥(activeSupport τ J_part r.1)) 1
      obtain ⟨Wtilde, -, ψ, hψ_strict, hWtilde_lim⟩ :=
        hcomp_unit.tendsto_subseq (x := Wtilde_n) fun k r _ ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          dsimp only [Wtilde_n]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hMn_pos k)),
            inv_mul_le_one₀ (hMn_pos k)]
          exact Finset.le_sup' (fun q : ↥S ↦ ‖Wn (sub (θ k)) q.1‖) (Finset.mem_attach S r)
      have hWt_r_lim : ∀ r : ↥S, Tendsto (fun k ↦ Wtilde_n (ψ k) r) atTop (𝓝 (Wtilde r)) :=
        fun r ↦ tendsto_pi_nhds.mp hWtilde_lim r
      have hsum_seq0 : Tendsto (fun k ↦
          ∑ r : ↥S, zeroExtendSubmatrix (activeSupport τ J_part r.1) (Wtilde_n (ψ k) r))
          atTop (𝓝 ((0 : ℝ) • U₀)) := by
        have hrew : ∀ k, (∑ r : ↥S, zeroExtendSubmatrix (activeSupport τ J_part r.1)
            (Wtilde_n (ψ k) r)) = (Mn (θ (ψ k)))⁻¹ • Un (sub (θ (ψ k))) := fun k ↦ by
          dsimp only [Wtilde_n]; simp_rw [map_smul]
          rw [← Finset.smul_sum,
            Finset.sum_coe_sort S
              (fun r ↦ zeroExtendSubmatrix (activeSupport τ J_part r) (Wn (sub (θ (ψ k))) r)),
            ← hU_n (sub (θ (ψ k)))]
        simp_rw [hrew]
        exact (hMn_inv_lim.comp hψ_strict.tendsto_atTop).smul
          (hUsub_lim.comp (hθ_strict.comp hψ_strict).tendsto_atTop)
      obtain ⟨hanti_tilde, hsum_tilde⟩ := anticomm_and_sum_of_tendsto
        (hXsub_lim.comp (hθ_strict.comp hψ_strict).tendsto_atTop) hWt_r_lim
        (fun k r ↦ by
          dsimp only [Wtilde_n, sub, Function.comp_apply]
          rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
            hanti_n (φ (ψ₀ (θ (ψ k)))) r.1 r.2, smul_zero]) hsum_seq0
      have hWtilde_zero := eq_smul_principalSubmatrix_of_anticomm_sum_eq
        hX₀ hne hJ hmax hind hUp_face hU₀_eq hanti_tilde hsum_tilde
      have hex_rk : ∀ k : ℕ, ∃ r : ↥S, ‖Wtilde_n (ψ k) r‖ = 1 := fun k ↦ by
        obtain ⟨r, -, hr_eq⟩ := Finset.exists_mem_eq_sup' hSne
          (fun q : ↥S ↦ ‖Wn (sub (θ (ψ k))) q.1‖)
        refine ⟨r, ?_⟩
        dsimp only [Wtilde_n]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hMn_pos (ψ k))), ← hr_eq,
          inv_mul_cancel₀ (hMn_pos (ψ k)).ne']
      choose rk hrk using hex_rk
      obtain ⟨r₀, hr₀_freq⟩ : ∃ r₀ : ↥S, ∀ N : ℕ, ∃ k ≥ N, rk k = r₀ := by
        by_contra! hno_r
        choose Nr hNr using hno_r
        exact hNr (rk (S.attach.sup' hSne Nr + 1)) (S.attach.sup' hSne Nr + 1)
          (Nat.le_succ_of_le (Finset.le_sup' Nr (Finset.mem_attach S _))) rfl
      have hlim_r₀ : Tendsto (fun k ↦ ‖Wtilde_n (ψ k) r₀‖) atTop (𝓝 0) := by
        have h0 := hWtilde_zero r₀; rw [zero_smul] at h0
        simpa only [Function.comp_def, h0, norm_zero] using
          (continuous_norm.tendsto _).comp (hWt_r_lim r₀)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_r₀) (1 / 2) (by norm_num)
      obtain ⟨k, hk_ge, hk_eq⟩ := hr₀_freq N
      have hdist_lt := hN k hk_ge
      rw [← hk_eq, hrk k, Real.dist_eq, sub_zero, abs_of_pos zero_lt_one] at hdist_lt
      linarith
  let Xcurve : ℝ → Matrix.SymmFrobenius P := fun ε ↦
    if ε ≤ 0 then X₀ else Xn (Nat.floor (1 / ε))
  let Wcurve : ∀ s : σ, ℝ → Matrix.SymmFrobenius ↥(activeSupport τ J_part s) := fun s ε ↦
    if ε ≤ 0 then principalSubmatrix (activeSupport τ J_part s) (U₀_part s)
    else Wn (Nat.floor (1 / ε)) s
  have hanti_curve : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), ∀ s ∈ S,
      (principalSubmatrix (activeSupport τ J_part s) (Xcurve ε)).toMatrix * (Wcurve s ε).toMatrix +
      (Wcurve s ε).toMatrix * (principalSubmatrix (activeSupport τ J_part s) (Xcurve ε)).toMatrix =
      0 := by
    refine Eventually.of_forall fun ε s hs ↦ ?_
    dsimp only [Xcurve, Wcurve]
    split_ifs with hε
    · obtain ⟨_, _, _, hcan_uniq, hPA_ii_iii⟩ := proposition_P_A hX₀ hne hJ hmax hdual hind
      obtain ⟨-, hXs_psd, hWs_psd, _⟩ := hPA_ii_iii s hs
      rw [← hcan_uniq U₀_part hUp_face hU₀_eq s hs] at hWs_psd
      have hinner0 : inner ℝ (principalSubmatrix (activeSupport τ J_part s) X₀)
          (principalSubmatrix (activeSupport τ J_part s) (U₀_part s)) = 0 := by
        rw [← inner_zeroExtendSubmatrix_left,
          zeroExtendSubmatrix_principalSubmatrix_of_mem_faceCpCone (hUp_face s hs)]
        exact inner_eq_zero_of_mem_faceCpCone hX₀ hτ hmax.1 hs (hUp_face s hs)
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul] at hinner0
      have hmul1 := ((ProperCone.mem_psdCone_iff.mp hXs_psd).trace_mul_eq_zero_iff
        (ProperCone.mem_psdCone_iff.mp hWs_psd)).mp hinner0
      rw [hmul1, ((ProperCone.mem_psdCone_iff.mp hXs_psd).mul_eq_zero_comm
        (ProperCone.mem_psdCone_iff.mp hWs_psd)).mp hmul1, add_zero]
    · exact hanti_n (Nat.floor (1 / ε)) s hs
  have hXcurve_lim : Tendsto Xcurve (𝓝[≥] (0 : ℝ)) (𝓝 X₀) := by
    dsimp only [Xcurve]; exact tendsto_ite_floor hXn_lim
  have hWcurve_lim : ∀ s ∈ S, Tendsto (Wcurve s) (𝓝[≥] (0 : ℝ))
      (𝓝 (principalSubmatrix (activeSupport τ J_part s) (U₀_part s))) := fun s hs ↦ by
    dsimp only [Wcurve]; exact tendsto_ite_floor (u := fun n ↦ Wn n s) (hWn_lim s hs)
  obtain ⟨ε₀, hε₀_pos, hPP4Z⟩ := theorem_PP4Z hne hJ hmax hdual hind hexact hUp_face hU₀_eq
    hXcurve_lim hWcurve_lim hanti_curve
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε₀)
  let εN : ℝ := 1 / ((N : ℝ) + 1)
  have hεN_pos : 0 < εN := by positivity
  have hεN_le : εN ≤ ε₀ := by
    dsimp only [εN]; rw [div_le_iff₀ (by positivity)]
    have h1 : 1 < (N : ℝ) * ε₀ := (div_lt_iff₀ hε₀_pos).mp hN; nlinarith
  have hfloor_N : Nat.floor (1 / εN) = N + 1 := by
    rw [show 1 / εN = ((N + 1 : ℕ) : ℝ) by dsimp only [εN]; rw [one_div_one_div]; push_cast; ring,
      Nat.floor_natCast]
  have hcomp_N := (hPP4Z εN ⟨hεN_pos.le, hεN_le⟩).2.2.2.2
  have hnot_leN : ¬ (εN ≤ 0) := not_le.mpr hεN_pos
  simp only [Xcurve, Wcurve, hnot_leN, ↓reduceIte, hfloor_N, ← hU_n (N + 1)] at hcomp_N
  exact hnot_comp (N + 1) hcomp_N

/-- **Interior case $T_a(X^0) = \emptyset$ (`\label{S-4}`, lines 733–737)**: if
$(X^0, U^0) \in \mathbb{C}(\mathcal{COP}(p))$ and $T_a(X^0) = \emptyset$, then
$X^0 \in \mathrm{int}\,\mathcal{COP}(p)$, $U^0 = 0$, and there exists $\varepsilon_0 > 0$ such
that for every $(X, U) \in \mathbb{S}(p) \times \mathbb{S}(p)$ with
$\mathrm{dist}((X, U), (X^0, U^0)) \le \varepsilon_0$, one has
$(X, U) \in \mathbb{C}(\mathcal{COP}(p)) \iff U = 0$. -/
theorem theorem_PP3_interior {P : Type*} [Fintype P]
    {X₀ U₀ : Matrix.SymmFrobenius P} (hXU₀ : (X₀, U₀) ∈ copositiveComplementaritySet P)
    (hempty : normZeroSet X₀ = ∅) :
    U₀ = 0 ∧ ∃ ε₀ > 0, ∀ X U : Matrix.SymmFrobenius P,
      dist (X, U) (X₀, U₀) ≤ ε₀ →
      ((X, U) ∈ copositiveComplementaritySet P ↔ U = 0) := by
  have hX₀_int : X₀ ∈ interior (copositiveCone P : Set (Matrix.SymmFrobenius P)) :=
    (normZeroSet_eq_empty_iff_mem_interior hXU₀.1).mp hempty
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior X₀ hX₀_int
  refine ⟨eq_zero_of_mem_interior_copositiveCone_of_mem_copositiveComplementaritySet hX₀_int hXU₀,
    δ / 2, half_pos hδ_pos, fun X U hdist ↦ ?_⟩
  have hX_int : X ∈ interior (copositiveCone P : Set (Matrix.SymmFrobenius P)) :=
    hball (Metric.mem_ball.mpr ((le_max_left (dist X X₀) (dist U U₀)).trans_lt
      (hdist.trans_lt (half_lt_self hδ_pos))))
  refine ⟨fun hXU ↦ eq_zero_of_mem_interior_copositiveCone_of_mem_copositiveComplementaritySet
    hX_int hXU, fun hU ↦ ?_⟩
  rw [hU]
  exact mem_copositiveComplementaritySet_iff.mpr
    ⟨interior_subset hX_int, (cpCone P).zero_mem, inner_zero_right X⟩

end TheoremPP3AndInterior

/-! ### 3. Worked $p = 3$ non-PSD example -/

section WorkedExampleP3

/-- Primal matrix $X^0 = \begin{pmatrix} 0 & 0 & 1 \\ 0 & 0 & 0 \\ 1 & 0 & 0 \end{pmatrix} +
a a^\top$ with $a = (1, -1, 1)^\top$ for the worked $p = 3$ example. -/
noncomputable def workedExX0 : Matrix.SymmFrobenius (Fin 3) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of ![![1, -1, 2], ![-1, 1, -1], ![2, -1, 1]])
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Dual matrix $U^0 = b b^\top + c c^\top$ with $b = (1, 1, 0)^\top$ and $c = (0, 1, 1)^\top$
for the worked $p = 3$ example. -/
noncomputable def workedExU0 : Matrix.SymmFrobenius (Fin 3) :=
  rankOneSymm ![1, 1, 0] + rankOneSymm ![0, 1, 1]

/-- Normalized vertices $\tau(0) = b / 2 = (1/2, 1/2, 0)^\top$ and
$\tau(1) = c / 2 = (0, 1/2, 1/2)^\top$ of $T_a(X^0)$ for the worked $p = 3$ example. -/
noncomputable def workedExTau : Fin 2 → Fin 3 → ℝ := fun j ↦
  if j = 0 then ![1 / 2, 1 / 2, 0] else ![0, 1 / 2, 1 / 2]

/-- Maximal zero cover $J(0) = \{0\}$, $J(1) = \{1\}$ for the worked $p = 3$ example. -/
def workedExPart : Fin 2 → Finset (Fin 2) := fun s ↦ {s}

/-- Canonical face-cone decomposition $U^0(0) = b b^\top$ and $U^0(1) = c c^\top$ for the worked
$p = 3$ example. -/
noncomputable def workedExUPart : Fin 2 → Matrix.SymmFrobenius (Fin 3) := fun s ↦
  if s = 0 then rankOneSymm ![1, 1, 0] else rankOneSymm ![0, 1, 1]

private lemma workedExX0_toMatrix :
    workedExX0.toMatrix = !![1, -1, 2; -1, 1, -1; 2, -1, 1] :=
  Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

private lemma workedExX0_quadForm (t : Fin 3 → ℝ) :
    t ⬝ᵥ (workedExX0.toMatrix *ᵥ t) = (t 0 - t 1 + t 2) ^ 2 + 2 * t 0 * t 2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, workedExX0_toMatrix]
  ring

private lemma workedEx_normZeroSet_eq :
    normZeroSet workedExX0 = {workedExTau 0, workedExTau 1} := by
  ext t
  rw [normZeroSet_def, Set.mem_ofPred_eq, workedExX0_quadForm, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨ht_simp, hq0⟩ ↦ ?_, ?_⟩
  · have ht0 := ht_simp.1 0; have ht1 := ht_simp.1 1; have ht2 := ht_simp.1 2
    have hsum : t 0 + t 1 + t 2 = 1 := by simpa only [Fin.sum_univ_three] using ht_simp.2
    have hlin := sq_eq_zero_iff.mp
      (show (t 0 - t 1 + t 2) ^ 2 = 0 by nlinarith [mul_nonneg ht0 ht2])
    rcases mul_eq_zero.mp (show t 0 * t 2 = 0 by nlinarith) with h0 | h2
    · right; ext k; fin_cases k <;> simp [workedExTau] <;> linarith
    · left; ext k; fin_cases k <;> simp [workedExTau] <;> linarith
  · rintro (rfl | rfl)
    · exact ⟨⟨fun k ↦ by fin_cases k <;> norm_num [workedExTau],
        by simp [Fin.sum_univ_three, workedExTau]; norm_num⟩, by simp [workedExTau]⟩
    · exact ⟨⟨fun k ↦ by fin_cases k <;> norm_num [workedExTau],
        by simp [Fin.sum_univ_three, workedExTau]; norm_num⟩, by simp [workedExTau]⟩

private lemma workedEx_activeSupport_zero :
    activeSupport workedExTau workedExPart 0 = {0, 1} := by
  ext k; rw [mem_activeSupport_iff]; fin_cases k <;> simp [workedExPart, workedExTau]

private lemma workedEx_activeSupport_one :
    activeSupport workedExTau workedExPart 1 = {1, 2} := by
  ext k; rw [mem_activeSupport_iff]; fin_cases k <;> simp [workedExPart, workedExTau]

private lemma anticommutator_submatrix_equiv_iff {Q : Finset (Fin 3)}
    (e : Fin 2 ≃ ↥Q) (X : Matrix.SymmFrobenius (Fin 3)) (W : Matrix.SymmFrobenius ↥Q) :
    (principalSubmatrix Q X).toMatrix * W.toMatrix +
      W.toMatrix * (principalSubmatrix Q X).toMatrix = 0 ↔
    (!![X.toMatrix (e 0).1 (e 0).1, X.toMatrix (e 0).1 (e 1).1;
        X.toMatrix (e 0).1 (e 1).1, X.toMatrix (e 1).1 (e 1).1] :
      Matrix (Fin 2) (Fin 2) ℝ) * (W.toMatrix.submatrix e e) +
      (W.toMatrix.submatrix e e) *
        (!![X.toMatrix (e 0).1 (e 0).1, X.toMatrix (e 0).1 (e 1).1;
            X.toMatrix (e 0).1 (e 1).1, X.toMatrix (e 1).1 (e 1).1] :
          Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  have hsum1 : ∀ a b, (∑ x : ↥Q, X.toMatrix a x.1 * W.toMatrix x b) =
      X.toMatrix a (e 0).1 * W.toMatrix (e 0) b + X.toMatrix a (e 1).1 * W.toMatrix (e 1) b :=
    fun a b ↦ by rw [← Equiv.sum_comp e, Fin.sum_univ_two]
  have hsum2 : ∀ a b, (∑ x : ↥Q, W.toMatrix a x * X.toMatrix x.1 b) =
      W.toMatrix a (e 0) * X.toMatrix (e 0).1 b + W.toMatrix a (e 1) * X.toMatrix (e 1).1 b :=
    fun a b ↦ by rw [← Equiv.sum_comp e, Fin.sum_univ_two]
  have hcomm := X.toMatrix_apply_comm (e 0).1 (e 1).1
  constructor
  · intro h; ext i j
    have hij := congrArg (fun M ↦ M (e i) (e j)) h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
      toMatrix_principalSubmatrix_apply, hsum1, hsum2, Matrix.submatrix_apply,
      Fin.sum_univ_two] at hij ⊢
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hcomm] at hij ⊢ <;>
      linarith
  · intro h; ext a b
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M (e.symm a) (e.symm b)) h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
      toMatrix_principalSubmatrix_apply, hsum1, hsum2, Matrix.submatrix_apply,
      Fin.sum_univ_two, Equiv.apply_symm_apply] at hij ⊢
    rcases Fin.exists_fin_two.mp ⟨e.symm a, rfl⟩ with ha | ha <;>
      rcases Fin.exists_fin_two.mp ⟨e.symm b, rfl⟩ with hb | hb <;>
      have ha' := e.symm_apply_eq.mp ha <;>
      have hb' := e.symm_apply_eq.mp hb <;>
      rw [ha, hb] at hij <;>
      rw [ha', hb'] at hij ⊢ <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hcomm] at hij ⊢ <;>
      linarith

/-- **Joint satisfiability of Assumptions j)–jjj) on a non-PSD copositive matrix (`\label{S-4}`,
lines 743–752)**: for `workedExX0` and `workedExU0`, we have
$(X^0, U^0) \in \mathbb{C}(\mathcal{COP}(3))$, $X^0 \notin \mathbb{S}_+(3)$,
$T_a(X^0) = \{\tau(0), \tau(1)\} \ne \emptyset$, $(J, \tau)$ indexes the vertices of
$\mathrm{conv}\,T_a(X^0)$, $(S, J(\cdot))$ is a maximal zero cover, Assumption j)
(`IsDualStrictlyComplementary`), Assumption jj) (`IsFaceSpanIndependent`), and Assumption jjj)
(`IsExactZeroAnnihilator`) all hold jointly, and $U^0 = U^0(0) + U^0(1)$ is the canonical
face-cone decomposition. -/
theorem workedEx_assumptions_j_jj_jjj :
    (workedExX0, workedExU0) ∈ copositiveComplementaritySet (Fin 3) ∧
    workedExX0 ∉ ProperCone.psdCone (Fin 3) ∧
    (normZeroSet workedExX0).Nonempty ∧
    IsZeroVertexIndexing workedExX0 Finset.univ workedExTau ∧
    IsMaximalZeroCover workedExX0 Finset.univ workedExTau Finset.univ workedExPart ∧
    IsDualStrictlyComplementary workedExX0 workedExU0 ∧
    IsFaceSpanIndependent workedExTau Finset.univ workedExPart ∧
    IsExactZeroAnnihilator workedExX0 workedExTau Finset.univ workedExPart ∧
    (∀ s ∈ (Finset.univ : Finset (Fin 2)),
      workedExUPart s ∈ faceCpCone workedExTau workedExPart s) ∧
    workedExU0 = ∑ s ∈ (Finset.univ : Finset (Fin 2)), workedExUPart s := by
  have hX0_cop : workedExX0 ∈ copositiveCone (Fin 3) := fun t ht ↦ by
    rw [workedExX0_quadForm]; nlinarith [sq_nonneg (t 0 - t 1 + t 2), mul_nonneg (ht 0) (ht 2)]
  have hX0_not_psd : workedExX0 ∉ ProperCone.psdCone (Fin 3) := by
    rw [ProperCone.mem_psdCone_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    rintro ⟨-, hpos⟩
    have hneg := hpos ![1, 1, -1]
    simp only [star_trivial] at hneg; rw [workedExX0_quadForm] at hneg; norm_num at hneg
  have hne : (normZeroSet workedExX0).Nonempty := by
    rw [workedEx_normZeroSet_eq]; exact ⟨workedExTau 0, Set.mem_insert _ _⟩
  have htau_inj : workedExTau 0 ≠ workedExTau 1 := fun h ↦ by
    have h0 := congrFun h 0; simp [workedExTau] at h0
  have hJ : IsZeroVertexIndexing workedExX0 Finset.univ workedExTau := by
    rw [isZeroVertexIndexing_iff]
    refine ⟨fun i _ j _ hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij htau_inj | exact absurd hij.symm htau_inj
    · have himg : workedExTau '' ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) =
          {workedExTau 0, workedExTau 1} := by ext v; simp [Fin.exists_fin_two, eq_comm]
      rw [himg, zeroVertexSet_def, workedEx_normZeroSet_eq]
      refine Subset.antisymm (fun v hv ↦ ?_) extremePoints_convexHull_subset
      have hconv_inv : ∀ w ∈ convexHull ℝ ({workedExTau 0, workedExTau 1} : Set (Fin 3 → ℝ)),
          0 ≤ w 0 ∧ 0 ≤ w 2 ∧ w 0 + w 2 = 1 / 2 ∧ w 1 = 1 / 2 := fun w hw ↦
        convexHull_min
          (t := {w : Fin 3 → ℝ | 0 ≤ w 0 ∧ 0 ≤ w 2 ∧ w 0 + w 2 = 1 / 2 ∧ w 1 = 1 / 2})
          (fun z hz ↦ by rcases hz with rfl | rfl <;> simp [workedExTau])
          (by rintro x ⟨hx0, hx2, hxsum, hx1⟩ y ⟨hy0, hy2, hysum, hy1⟩ a b ha hb hab
              exact ⟨add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0),
                add_nonneg (mul_nonneg ha hx2) (mul_nonneg hb hy2),
                by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith,
                by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx1, hy1]; nlinarith⟩) hw
      rcases hv with rfl | rfl
      · refine ⟨subset_convexHull ℝ _ (Set.mem_insert _ _),
          fun x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
        obtain ⟨hx0, hx2, hxsum, hx1⟩ := hconv_inv x hx
        obtain ⟨hy0, hy2, hysum, hy1⟩ := hconv_inv y hy
        have hc0 : a * x 0 + b * y 0 = 1 / 2 := by
          have hcomb0 := congrFun hcomb 0
          simp [workedExTau] at hcomb0
          linarith
        have hx0_eq : x 0 = 1 / 2 := by nlinarith
        ext k; fin_cases k <;> simp [workedExTau] <;> linarith
      · refine ⟨subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
          fun x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
        obtain ⟨hx0, hx2, hxsum, hx1⟩ := hconv_inv x hx
        obtain ⟨hy0, hy2, hysum, hy1⟩ := hconv_inv y hy
        have hc2 : a * x 2 + b * y 2 = 1 / 2 := by
          have hcomb2 := congrFun hcomb 2
          simp [workedExTau] at hcomb2
          linarith
        have hx2_eq : x 2 = 1 / 2 := by nlinarith
        ext k; fin_cases k <;> simp [workedExTau] <;> linarith
  have hcomp0 : (workedExX0, workedExU0) ∈ copositiveComplementaritySet (Fin 3) := by
    rw [mem_copositiveComplementaritySet_iff]
    refine ⟨hX0_cop, (cpCone (Fin 3)).add_mem
      (rankOneSymm_mem_cpCone fun k ↦ by fin_cases k <;> norm_num)
      (rankOneSymm_mem_cpCone fun k ↦ by fin_cases k <;> norm_num), ?_⟩
    simp [workedExU0, inner_add_right, inner_rankOneSymm_right, dotProduct, Matrix.mulVec,
      Fin.sum_univ_three, workedExX0_toMatrix]
  have hnot_compat : ¬ ZeroCompatible workedExX0 (workedExTau 0) (workedExTau 1) := by
    rw [zeroCompatible_iff_dotProduct_eq_zero hX0_cop (hJ.mem_normZeroSet (Finset.mem_univ 0))
      (hJ.mem_normZeroSet (Finset.mem_univ 1))]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, workedExX0_toMatrix, workedExTau]
    norm_num
  have hmax_s : ∀ s ∈ (Finset.univ : Finset (Fin 2)),
      IsMaximalZeroClique workedExX0 Finset.univ workedExTau (workedExPart s) := by
    intro s _
    refine ⟨⟨Finset.subset_univ _, ⟨s, Finset.mem_singleton_self s⟩, fun i hi j hj ↦ ?_⟩,
      fun C' hC' hsub ↦ ?_⟩
    · simp only [workedExPart, Finset.mem_singleton] at hi hj; rw [hi, hj]
      exact zeroCompatible_refl hX0_cop (hJ.mem_normZeroSet (Finset.mem_univ s))
    · ext j
      refine ⟨fun hj ↦ hsub hj, fun hjC' ↦ ?_⟩
      rw [workedExPart, Finset.mem_singleton]
      by_contra hjs
      fin_cases s <;> fin_cases j <;> simp at hjs
      · exact hnot_compat (hC'.2.2 0 (hsub (Finset.mem_singleton_self 0)) 1 hjC')
      · exact hnot_compat (hC'.2.2 0 hjC' 1 (hsub (Finset.mem_singleton_self 1)))
  have hmax : IsMaximalZeroCover workedExX0 Finset.univ workedExTau Finset.univ workedExPart := by
    rw [isMaximalZeroCover_iff_maximalCliques hX0_cop
      (fun j _ ↦ hJ.mem_normZeroSet (Finset.mem_univ j)) ⟨0, Finset.mem_univ 0⟩]
    refine ⟨fun s₁ _ s₂ _ hsub ↦ by
        simpa only [workedExPart, Finset.singleton_inj] using hsub,
      hmax_s, fun C hC ↦ ?_⟩
    obtain ⟨s, hsC⟩ := hC.1.2.1
    exact ⟨s, Finset.mem_univ s,
      (hmax_s s (Finset.mem_univ s)).2 C hC.1 (Finset.singleton_subset_iff.mpr hsC)⟩
  have hUp_face : ∀ s ∈ (Finset.univ : Finset (Fin 2)),
      workedExUPart s ∈ faceCpCone workedExTau workedExPart s := fun s _ ↦ by
    rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
    · rw [show workedExUPart 0 = (4 : ℝ) • rankOneSymm (workedExTau 0) by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [workedExUPart, workedExTau, toMatrix_rankOneSymm_apply] <;> norm_num]
      exact (faceCpCone _ _ 0).smul_mem (by norm_num) (rankOneSymm_mem_faceCpCone_of_mem_hull
        (PointedCone.subset_hull
          (tau_mem_normZeroFace workedExTau workedExPart (Finset.mem_singleton_self 0))))
    · rw [show workedExUPart 1 = (4 : ℝ) • rankOneSymm (workedExTau 1) by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [workedExUPart, workedExTau, toMatrix_rankOneSymm_apply] <;> norm_num]
      exact (faceCpCone _ _ 1).smul_mem (by norm_num) (rankOneSymm_mem_faceCpCone_of_mem_hull
        (PointedCone.subset_hull
          (tau_mem_normZeroFace workedExTau workedExPart (Finset.mem_singleton_self 1))))
  have hU0_sum : workedExU0 = ∑ s ∈ (Finset.univ : Finset (Fin 2)), workedExUPart s := by
    simp [Fin.sum_univ_two, workedExU0, workedExUPart]
  have hdual : IsDualStrictlyComplementary workedExX0 workedExU0 := by
    rw [isDualStrictlyComplementary_iff_exists_pos_upperPairs hX0_cop hne hJ hmax]
    refine ⟨workedExUPart, hUp_face, hU0_sum, fun s _ ↦ ?_⟩
    rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
    · refine ⟨fun _ ↦ 1, 0, fun i ↦ Fin.elim0 i, fun _ _ ↦ by norm_num, fun i ↦ Fin.elim0 i, ?_⟩
      rw [show upperPairs (workedExPart 0) = {(0, 0)} by decide, Finset.sum_singleton]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [workedExUPart, workedExTau, toMatrix_rankOneSymm_apply] <;> norm_num
    · refine ⟨fun _ ↦ 1, 0, fun i ↦ Fin.elim0 i, fun _ _ ↦ by norm_num, fun i ↦ Fin.elim0 i, ?_⟩
      rw [show upperPairs (workedExPart 1) = {(1, 1)} by decide, Finset.sum_singleton]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [workedExUPart, workedExTau, toMatrix_rankOneSymm_apply] <;> norm_num
  have hind : IsFaceSpanIndependent workedExTau Finset.univ workedExPart := by
    rw [isFaceSpanIndependent_iff_isUpperPairBasisIndependent workedExTau Finset.univ
      workedExPart workedExPart (fun _ _ ↦ Subset.rfl)
      (fun s _ ↦ Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
        rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
        · have h1 := congrFun hc 0
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
          have huniv0 : (Finset.univ : Finset ↥(workedExPart 0)) =
              {⟨0, Finset.mem_singleton_self 0⟩} := by
            ext x
            simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Subtype.ext (Finset.mem_singleton.mp (show x.1 ∈ ({0} : Finset (Fin 2)) from x.2))
          have hi_eq : i = ⟨0, Finset.mem_singleton_self 0⟩ :=
            Subtype.ext (Finset.mem_singleton.mp (show i.1 ∈ ({0} : Finset (Fin 2)) from i.2))
          subst hi_eq
          rw [huniv0, Finset.sum_singleton] at h1
          simp only [workedExTau] at h1; norm_num at h1; exact h1
        · have h1 := congrFun hc 2
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
          have huniv1 : (Finset.univ : Finset ↥(workedExPart 1)) =
              {⟨1, Finset.mem_singleton_self 1⟩} := by
            ext x
            simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Subtype.ext (Finset.mem_singleton.mp (show x.1 ∈ ({1} : Finset (Fin 2)) from x.2))
          have hi_eq : i = ⟨1, Finset.mem_singleton_self 1⟩ :=
            Subtype.ext (Finset.mem_singleton.mp (show i.1 ∈ ({1} : Finset (Fin 2)) from i.2))
          subst hi_eq
          rw [huniv1, Finset.sum_singleton] at h1
          simp only [workedExTau] at h1; norm_num at h1; exact h1)
      (fun _ _ ↦ rfl), isUpperPairBasisIndependent_def, Fintype.linearIndependent_iff]
    intro c hc sp
    have h00 := congrArg (fun M : Matrix.SymmFrobenius (Fin 3) ↦ M.toMatrix 0 0) hc
    have h22 := congrArg (fun M : Matrix.SymmFrobenius (Fin 3) ↦ M.toMatrix 2 2) hc
    simp only [Fintype.sum_sigma, map_sum, map_smul, map_zero, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h00 h22
    have hup0 : upperPairs (workedExPart 0) = {(0, 0)} := by decide
    have hup1 : upperPairs (workedExPart 1) = {(1, 1)} := by decide
    have huniv_fin2 : (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 2))) =
        {⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases Fin.exists_fin_two.mp ⟨x.1, rfl⟩ with h0 | h1
      · left; exact Subtype.ext h0
      · right; exact Subtype.ext h1
    have huniv_up0 : (Finset.univ : Finset ↥(upperPairs (workedExPart 0))) =
        {⟨(0, 0), by simp [hup0]⟩} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (Finset.mem_singleton.mp (by simpa only [hup0] using x.2))
    have huniv_up1 : (Finset.univ : Finset ↥(upperPairs (workedExPart 1))) =
        {⟨(1, 1), by simp [hup1]⟩} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (Finset.mem_singleton.mp (by simpa only [hup1] using x.2))
    have hc0 : c ⟨⟨0, Finset.mem_univ 0⟩, ⟨(0, 0), by simp [hup0]⟩⟩ = 0 := by
      rw [huniv_fin2, Finset.sum_pair (by decide), huniv_up0, huniv_up1,
        Finset.sum_singleton, Finset.sum_singleton] at h00
      simp only [workedExTau, toMatrix_rankOneSymm_apply] at h00; norm_num at h00; exact h00
    have hc1 : c ⟨⟨1, Finset.mem_univ 1⟩, ⟨(1, 1), by simp [hup1]⟩⟩ = 0 := by
      rw [huniv_fin2, Finset.sum_pair (by decide), huniv_up0, huniv_up1,
        Finset.sum_singleton, Finset.sum_singleton] at h22
      simp only [workedExTau, toMatrix_rankOneSymm_apply] at h22; norm_num at h22; exact h22
    rcases sp with ⟨⟨s, _⟩, ⟨p, hp_mem⟩⟩
    rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
    · rw [hup0, Finset.mem_singleton] at hp_mem; subst hp_mem; exact hc0
    · rw [hup1, Finset.mem_singleton] at hp_mem; subst hp_mem; exact hc1
  have hexact : IsExactZeroAnnihilator workedExX0 workedExTau Finset.univ workedExPart := by
    intro s _ j hj; simp only [workedExPart, Finset.mem_singleton] at hj; subst j
    ext k; rw [mem_zeroAnnihilator_iff]
    rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;> fin_cases k
    · simp [workedEx_activeSupport_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        workedExX0_toMatrix, workedExTau]
    · simp [workedEx_activeSupport_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        workedExX0_toMatrix, workedExTau]
    · simp [workedEx_activeSupport_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        workedExX0_toMatrix, workedExTau]; norm_num
    · simp [workedEx_activeSupport_one, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        workedExX0_toMatrix, workedExTau]; norm_num
    · simp [workedEx_activeSupport_one, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        workedExX0_toMatrix, workedExTau]
    · simp [workedEx_activeSupport_one, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        workedExX0_toMatrix, workedExTau]
  exact ⟨hcomp0, hX0_not_psd, hne, hJ, hmax, hdual, hind, hexact, hUp_face, hU0_sum⟩

/-- **Explicit $2 \times 2$ defining system `(\ref{sys1})`–`(\ref{sys2})` for the worked $p = 3$
example (`\label{S-4}`, lines 754–811)**: there exists $\varepsilon_0 > 0$ such that every pair
$(X, U) \in \mathbb{S}(3) \times \mathbb{S}(3)$ with
$\mathrm{dist}((X, U), (X^0, U^0)) \le \varepsilon_0$ belongs to
$\mathbb{C}(\mathcal{COP}(3))$ if and only if there exist symmetric $2 \times 2$ matrices
$W(1), W(2) \in \mathbb{S}(2)$ solving the two $2 \times 2$ anticommutator systems on
$P_*(0) = \{0, 1\}$ and $P_*(1) = \{1, 2\}$ with
$$U = \begin{pmatrix}
w_{11}(1) & w_{12}(1) & 0 \\
w_{12}(1) & w_{22}(1) + w_{22}(2) & w_{23}(2) \\
0 & w_{23}(2) & w_{33}(2)
\end{pmatrix}.$$ -/
theorem workedEx_defining_system_iff :
    ∃ ε₀ > 0, ∀ X U : Matrix.SymmFrobenius (Fin 3),
      dist (X, U) (workedExX0, workedExU0) ≤ ε₀ →
      ((X, U) ∈ copositiveComplementaritySet (Fin 3) ↔
        ∃ W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ,
          W₁.IsSymm ∧ W₂.IsSymm ∧
          (!![X.toMatrix 0 0, X.toMatrix 0 1; X.toMatrix 0 1, X.toMatrix 1 1] :
            Matrix (Fin 2) (Fin 2) ℝ) * W₁ +
            W₁ * (!![X.toMatrix 0 0, X.toMatrix 0 1; X.toMatrix 0 1, X.toMatrix 1 1] :
              Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
          (!![X.toMatrix 1 1, X.toMatrix 1 2; X.toMatrix 1 2, X.toMatrix 2 2] :
            Matrix (Fin 2) (Fin 2) ℝ) * W₂ +
            W₂ * (!![X.toMatrix 1 1, X.toMatrix 1 2; X.toMatrix 1 2, X.toMatrix 2 2] :
              Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
          U.toMatrix =
            !![W₁ 0 0, W₁ 0 1, 0;
               W₁ 0 1, W₁ 1 1 + W₂ 0 0, W₂ 0 1;
               0, W₂ 0 1, W₂ 1 1]) := by
  obtain ⟨hcomp0, -, hne, hJ, hmax, hdual, hind, hexact, -, -⟩ := workedEx_assumptions_j_jj_jjj
  obtain ⟨ε₀, hε₀_pos, hPP3⟩ := theorem_PP3 hcomp0 hne hJ hmax hdual hind hexact
  let e₀ : Fin 2 ≃ ↥(activeSupport workedExTau workedExPart 0) :=
    { toFun := fun i ↦ if i = 0 then ⟨0, by simp [workedEx_activeSupport_zero]⟩
        else ⟨1, by simp [workedEx_activeSupport_zero]⟩
      invFun := fun k ↦ if k.1 = 0 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun k ↦ by
        obtain ⟨k, hk⟩ := k
        rw [workedEx_activeSupport_zero, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> rfl }
  let e₁ : Fin 2 ≃ ↥(activeSupport workedExTau workedExPart 1) :=
    { toFun := fun i ↦ if i = 0 then ⟨1, by simp [workedEx_activeSupport_one]⟩
        else ⟨2, by simp [workedEx_activeSupport_one]⟩
      invFun := fun k ↦ if k.1 = 1 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun k ↦ by
        obtain ⟨k, hk⟩ := k
        rw [workedEx_activeSupport_one, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> rfl }
  refine ⟨ε₀, hε₀_pos, fun X U hdist ↦ ?_⟩
  rw [hPP3 X U hdist]
  refine ⟨?_, ?_⟩
  · rintro ⟨W, hanti, hU_eq⟩
    refine ⟨(W 0).toMatrix.submatrix e₀ e₀, (W 1).toMatrix.submatrix e₁ e₁,
      by ext i j; dsimp only [Matrix.transpose_apply, Matrix.submatrix_apply]
         exact (W 0).toMatrix_apply_comm _ _,
      by ext i j; dsimp only [Matrix.transpose_apply, Matrix.submatrix_apply]
         exact (W 1).toMatrix_apply_comm _ _,
      (anticommutator_submatrix_equiv_iff e₀ X (W 0)).mp (hanti 0 (Finset.mem_univ 0)),
      (anticommutator_submatrix_equiv_iff e₁ X (W 1)).mp (hanti 1 (Finset.mem_univ 1)), ?_⟩
    rw [hU_eq, Fin.sum_univ_two]
    ext i j
    have h01 := (W 0).toMatrix_apply_comm ⟨1, by simp [workedEx_activeSupport_zero]⟩
      ⟨0, by simp [workedEx_activeSupport_zero]⟩
    have h12 := (W 1).toMatrix_apply_comm ⟨2, by simp [workedEx_activeSupport_one]⟩
      ⟨1, by simp [workedEx_activeSupport_one]⟩
    fin_cases i <;> fin_cases j <;>
      simp [e₀, e₁, workedEx_activeSupport_zero, workedEx_activeSupport_one,
        toMatrix_zeroExtendSubmatrix_apply_mem, toMatrix_zeroExtendSubmatrix_apply_notMem_left,
        toMatrix_zeroExtendSubmatrix_apply_notMem_right, h01, h12]
  · rintro ⟨W₁, W₂, hW₁, hW₂, hsys1, hsys2, hU_mat⟩
    let W0_symm : Matrix.SymmFrobenius ↥(activeSupport workedExTau workedExPart 0) :=
      Matrix.SymmFrobenius.ofIsSymm (W₁.submatrix e₀.symm e₀.symm)
        (by
          ext i j
          dsimp only [Matrix.transpose_apply, Matrix.submatrix_apply]
          exact hW₁.apply _ _)
    let W1_symm : Matrix.SymmFrobenius ↥(activeSupport workedExTau workedExPart 1) :=
      Matrix.SymmFrobenius.ofIsSymm (W₂.submatrix e₁.symm e₁.symm)
        (by
          ext i j
          dsimp only [Matrix.transpose_apply, Matrix.submatrix_apply]
          exact hW₂.apply _ _)
    have hW0_mat : W0_symm.toMatrix = W₁.submatrix e₀.symm e₀.symm :=
      Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _
    have hW1_mat : W1_symm.toMatrix = W₂.submatrix e₁.symm e₁.symm :=
      Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _
    let W_fn : ∀ s : Fin 2, Matrix.SymmFrobenius ↥(activeSupport workedExTau workedExPart s) :=
      fun s ↦ match s with | ⟨0, _⟩ => W0_symm | ⟨1, _⟩ => W1_symm
    refine ⟨W_fn, fun s _ ↦ ?_, ?_⟩
    · rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
      · refine (anticommutator_submatrix_equiv_iff e₀ X W0_symm).mpr ?_
        have hsub0 : W0_symm.toMatrix.submatrix e₀ e₀ = W₁ := by
          ext i j; simp [hW0_mat]
        rwa [hsub0]
      · refine (anticommutator_submatrix_equiv_iff e₁ X W1_symm).mpr ?_
        have hsub1 : W1_symm.toMatrix.submatrix e₁ e₁ = W₂ := by
          ext i j; simp [hW1_mat]
        rwa [hsub1]
    · ext i j
      rw [hU_mat, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [W_fn, hW0_mat, hW1_mat, e₀, e₁,
          workedEx_activeSupport_zero, workedEx_activeSupport_one,
          toMatrix_zeroExtendSubmatrix_apply_mem, toMatrix_zeroExtendSubmatrix_apply_notMem_left,
          toMatrix_zeroExtendSubmatrix_apply_notMem_right, hW₁.apply, hW₂.apply]

end WorkedExampleP3

end Papers.arxiv_2404_17375
