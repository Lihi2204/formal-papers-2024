module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Piotr Koszmider,
   "Products of C*-algebras that do not embed into the Calkin algebra", arXiv:2412.11191,
   https://arxiv.org/abs/2412.11191, DOI: https://doi.org/10.4064/fm250516-22-9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11191.CohenTruthBridge
public import Papers.arxiv_2412_11191.HilbertEstimateAndReductions

/-!
# Section 3: Non-Compact Projection Products and Non-Embeddability of $(c_0(2^\omega))^\mathbb{N}$

Formalizes Proposition `\label{non-compact}` and Theorem `\label{theorem_embedding_calkin}` of
Damian Głodkowski and Piotr Koszmider, *Products of C*-algebras that do not embed into the Calkin
algebra* (`arXiv:2412.11191`), under standard Lean axioms (`main.tex:733-1033`):

1. **Functoriality of $(c_0(I))^{\mathbb{N}}$ along index equivalences (`c0EquivOfEquiv`,
   `lpC0EquivOfEquiv`)**: any bijection $e : I \simeq J$ induces a $*$-algebra isomorphism
   $(c_0(I))^{\mathbb{N}} \simeq⋆ₐ[ℂ] (c_0(J))^{\mathbb{N}}$.
2. **Proposition `\label{non-compact}` (`exists_disjoint_noncompact_prod`)**: in a Cohen generic
   extension $M[G] = V$ over $M \models \mathrm{ZFC} + \mathsf{CH}$, any families
   $(E_{n,\alpha})_{n \in \mathbb{N}, \alpha < \omega_2^M}$ and
   $(B_\gamma)_{\gamma \in (\omega_2^M)^{\mathbb{N}}}$ of non-compact projections in
   $\mathcal{B}(\ell_2)$ satisfying $E_{n,\gamma(n)} \le^{\mathcal{K}} B_\gamma$ admit disjoint
   $\gamma_1, \gamma_2 \in (\omega_2^M)^{\mathbb{N}}$ with $B_{\gamma_1} B_{\gamma_2} \notin
   \mathcal{K}(\ell_2)$.
3. **Theorem `\label{theorem_embedding_calkin}` (`no_emb_c0ContinuumProd_calkin`)**: in the Cohen
   model (`ZFClass.IsCohenModel`), there is no injective non-unital $*$-homomorphism
   $(c_0(2^{\aleph_0}))^{\mathbb{N}} \to⋆ₙₐ[\mathbb{C}] \mathcal{Q}(\ell_2)$.
-/

public section

open Filter Set Topology ZFClass
open scoped CStarAlgebra ENNReal NNReal lp

namespace Papers.arxiv_2412_11191

/-! ### 1. Transport of $(c_0(I))^{\mathbb{N}}$ Along Index Bijections -/

section IndexTransport

universe u v

/-- Any equivalence `e : I ≃ J` induces a $*$-algebra isomorphism `c0 I ≃⋆ₐ[ℂ] c0 J`. -/
noncomputable def c0EquivOfEquiv {I : Type u} {J : Type v} (e : I ≃ J) : c0 I ≃⋆ₐ[ℂ] c0 J :=
  let _ : TopologicalSpace I := ⊥
  let _ : TopologicalSpace J := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have : DiscreteTopology J := ⟨rfl⟩
  { toFun := fun x ↦
      ZeroAtInftyContinuousMap.mkOfDiscrete (fun j ↦ x (e.symm j))
        (x.tendsto_cofinite.comp e.symm.injective.tendsto_cofinite)
    invFun := fun y ↦
      ZeroAtInftyContinuousMap.mkOfDiscrete (fun i ↦ y (e i))
        (y.tendsto_cofinite.comp e.injective.tendsto_cofinite)
    left_inv := fun x ↦ by
      ext i
      simp
    right_inv := fun y ↦ by
      ext j
      simp
    map_mul' := fun x y ↦ by
      ext j
      simp
    map_add' := fun x y ↦ by
      ext j
      simp
    map_smul' := fun c x ↦ by
      ext j
      simp
    map_star' := fun x ↦ by
      ext j
      simp }

/-- Evaluation of `c0EquivOfEquiv e x` at `j : J`. -/
@[simp]
theorem c0EquivOfEquiv_apply {I : Type u} {J : Type v} (e : I ≃ J) (x : c0 I) (j : J) :
    c0EquivOfEquiv e x j = x (e.symm j) := by
  simp [c0EquivOfEquiv]

private lemma norm_c0EquivOfEquiv {I : Type u} {J : Type v} (e : I ≃ J) (x : c0 I) :
    ‖c0EquivOfEquiv e x‖ = ‖x‖ := by
  let _ : TopologicalSpace I := ⊥
  let _ : TopologicalSpace J := ⊥
  have h1 : ‖c0EquivOfEquiv e x‖ ≤ ‖x‖ :=
    (ZeroAtInftyContinuousMap.norm_le (norm_nonneg x)).mpr fun j ↦ by
      rw [c0EquivOfEquiv_apply]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm x (e.symm j)
  have h2 : ‖x‖ ≤ ‖c0EquivOfEquiv e x‖ :=
    (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun i ↦ by
      have hi : x i = c0EquivOfEquiv e x (e i) := by simp
      rw [hi]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm (c0EquivOfEquiv e x) (e i)
  exact le_antisymm h1 h2

private noncomputable def lpC0Map {I : Type u} {J : Type v} (e : I ≃ J)
    (s : lp (fun _ : ℕ ↦ c0 I) ⊤) : lp (fun _ : ℕ ↦ c0 J) ⊤ :=
  ⟨fun m ↦ c0EquivOfEquiv e (s m),
    memℓp_infty ⟨‖s‖, by
      rintro _ ⟨m, rfl⟩
      dsimp only
      rw [norm_c0EquivOfEquiv]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero s m⟩⟩

private lemma lpC0Map_apply {I : Type u} {J : Type v} (e : I ≃ J)
    (s : lp (fun _ : ℕ ↦ c0 I) ⊤) (m : ℕ) :
    lpC0Map e s m = c0EquivOfEquiv e (s m) := rfl

/-- Any equivalence `e : I ≃ J` induces a $*$-algebra isomorphism
`lp (fun _ : ℕ ↦ c0 I) ⊤ ≃⋆ₐ[ℂ] lp (fun _ : ℕ ↦ c0 J) ⊤`. -/
noncomputable def lpC0EquivOfEquiv {I : Type u} {J : Type v} (e : I ≃ J) :
    lp (fun _ : ℕ ↦ c0 I) ⊤ ≃⋆ₐ[ℂ] lp (fun _ : ℕ ↦ c0 J) ⊤ where
  toFun := lpC0Map e
  invFun := lpC0Map e.symm
  left_inv s := by
    refine lp.ext (funext fun m ↦ ?_)
    let _ : TopologicalSpace I := ⊥
    ext i
    rw [lpC0Map_apply, lpC0Map_apply, c0EquivOfEquiv_apply, c0EquivOfEquiv_apply]
    simp
  right_inv t := by
    refine lp.ext (funext fun m ↦ ?_)
    let _ : TopologicalSpace J := ⊥
    ext j
    rw [lpC0Map_apply, lpC0Map_apply, c0EquivOfEquiv_apply, c0EquivOfEquiv_apply]
    simp
  map_mul' s₁ s₂ := by
    refine lp.ext (funext fun m ↦ ?_)
    simp only [lp.infty_coeFn_mul, Pi.mul_apply, lpC0Map_apply, map_mul]
  map_add' s₁ s₂ := by
    refine lp.ext (funext fun m ↦ ?_)
    simp only [lp.coeFn_add, Pi.add_apply, lpC0Map_apply, map_add]
  map_smul' c s := by
    refine lp.ext (funext fun m ↦ ?_)
    simp only [lp.coeFn_smul, Pi.smul_apply, lpC0Map_apply, map_smul]
  map_star' s := by
    refine lp.ext (funext fun m ↦ ?_)
    simp only [lp.star_apply, lpC0Map_apply, map_star]

/-- Evaluation of `lpC0EquivOfEquiv e s` at `(m, j)`. -/
@[simp]
theorem lpC0EquivOfEquiv_apply {I : Type u} {J : Type v} (e : I ≃ J)
    (s : lp (fun _ : ℕ ↦ c0 I) ⊤) (m : ℕ) (j : J) :
    lpC0EquivOfEquiv e s m j = s m (e.symm j) := by
  change lpC0Map e s m j = s m (e.symm j)
  rw [lpC0Map_apply, c0EquivOfEquiv_apply]

end IndexTransport

/-! ### 2. Proposition `\label{non-compact}` and Theorem `\label{theorem_embedding_calkin}` -/

section MainNonCompactSection3

universe w

/-- **Proposition `\label{non-compact}`** (generalized by omitting the redundant non-compactness
hypothesis on `B γ`, which follows from `hE_nc` and `hle` since `B γ ∈ K(ℓ₂)` and
`B γ * E n (γ n) - E n (γ n) ∈ K(ℓ₂)` imply `E n (γ n) ∈ K(ℓ₂)`): in any Cohen generic
extension $M[G] = V$ over a transitive model $M \models \mathrm{ZFC} + \mathsf{CH}$ by
$\mathrm{Fn}^M((\omega_2)^M, 2)$, given non-compact star projections $E_{n,\alpha} \in
\mathcal{B}(\ell_2)$ ($n \in \mathbb{N}$, $\alpha \in (\omega_2)^M$) and star projections
$B_\gamma \in \mathcal{B}(\ell_2)$ ($\gamma \in ((\omega_2)^M)^{\mathbb{N}}$) satisfying
$E_{n, \gamma(n)} \le^{\mathcal{K}} B_\gamma$ for all $\gamma$ and $n$, there exist disjoint
$\gamma_1, \gamma_2 : \mathbb{N} \to (\omega_2)^M$ such that $B_{\gamma_1} B_{\gamma_2} \notin
\mathcal{K}(\ell_2)$. -/
theorem exists_disjoint_noncompact_prod
    {M : ZFClass.{w}} {G : Set ZFSet.{w}}
    (hExt : M.IsCohenExtensionAt M.modelOmegaTwo G)
    (hUniv : M.genericExtension G = Set.univ)
    (E : ℕ → OmegaTwoIdx M → L2 →L[ℂ] L2)
    (B : (ℕ → OmegaTwoIdx M) → L2 →L[ℂ] L2)
    (hE_proj : ∀ n α, IsStarProjection (E n α))
    (hE_nc : ∀ n α, E n α ∉ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2)
    (hB_proj : ∀ γ, IsStarProjection (B γ))
    (hle : ∀ γ n, E n (γ n) ≤^K B γ) :
    ∃ γ₁ γ₂ : ℕ → OmegaTwoIdx M,
      (∀ n : ℕ, γ₁ n ≠ γ₂ n) ∧
      Disjoint (Set.range fun n : ℕ ↦ (n, γ₁ n)) (Set.range fun n : ℕ ↦ (n, γ₂ n)) ∧
      B γ₁ * B γ₂ ∉ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2 := by
  classical
  obtain ⟨eCode⟩ := equivFinOneSqrtRatNat
  have hVery : ∀ (n : ℕ) (α : OmegaTwoIdx M),
      ∃ v : ℕ → L2, IsVeryOrthonormal v ∧
        ∀ l : ℕ, 1 - 1 / (l + 1 : ℝ) ≤ ‖E n α (v l)‖ :=
    fun n α ↦ exists_veryOrthonormal_of_noncompact_proj (hE_proj n α) (hE_nc n α)
  let vSeq : ℕ → OmegaTwoIdx M → ℕ → L2 := fun n α ↦ Classical.choose (hVery n α)
  have hvVery : ∀ n α, IsVeryOrthonormal (vSeq n α) :=
    fun n α ↦ (Classical.choose_spec (hVery n α)).1
  have hvNorm : ∀ n α (l : ℕ), 1 - 1 / (l + 1 : ℝ) ≤ ‖E n α (vSeq n α l)‖ :=
    fun n α ↦ (Classical.choose_spec (hVery n α)).2
  let c : ℕ → OmegaTwoIdx M → ℕ → ℕ := fun n α l ↦
    eCode ⟨vSeq n α l, (hvVery n α).mem_finOneSqrtRat l⟩
  have hModK : ∀ (γ : ℕ → OmegaTwoIdx M) (n : ℕ),
      ∃ f_K : ℕ → ℕ, ∀ {v : ℕ → L2}, IsVeryOrthonormal v →
        ∀ k l : ℕ, f_K k ≤ l → ‖(E n (γ n) - B γ * E n (γ n)) (v l)‖ ≤ 1 / (k + 1 : ℝ) := by
    intro γ n
    have hK : E n (γ n) - B γ * E n (γ n) ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2 := by
      have hneg := (ContinuousLinearMap.compactTwoSidedIdeal ℂ L2).neg_mem
        ((essentialProjLe_iff.mp (hle γ n)))
      simpa [neg_sub] using hneg
    exact exists_modulus_compact_veryOrthonormal hK
  let hOfSeq : (ℕ → OmegaTwoIdx M) → ℕ → ℕ := fun γ n ↦ Classical.choose (hModK γ n) 100
  obtain ⟨γ₁, γ₂, hγ_ne, hComb⟩ := exists_cohen_combinatorial_pair hExt hUniv c hOfSeq
  have hγ_disj :
      Disjoint (Set.range fun n : ℕ ↦ (n, γ₁ n)) (Set.range fun n : ℕ ↦ (n, γ₂ n)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
    obtain ⟨rfl, heq⟩ := Prod.mk.inj hm
    exact hγ_ne m heq.symm
  refine ⟨γ₁, γ₂, hγ_ne, hγ_disj, ?_⟩
  intro hBB_cpt
  obtain ⟨f_BB, hf_BB⟩ := exists_modulus_compact_veryOrthonormal hBB_cpt
  let m : ℕ := f_BB 99
  let U₁ : ℕ → ℕ → Prop := fun n c₀ ↦ (99 / 100 : ℝ) < ‖E n (γ₁ n) (eCode.symm c₀).1‖
  let U₂ : ℕ → ℕ → Prop := fun n c₀ ↦ (99 / 100 : ℝ) < ‖E n (γ₂ n) (eCode.symm c₀).1‖
  let W₁ : ℕ → ℕ → Prop := fun n c₀ ↦
    ‖(E n (γ₁ n) - B γ₁ * E n (γ₁ n)) (eCode.symm c₀).1‖ < 1 / 100
  let W₂ : ℕ → ℕ → Prop := fun n c₀ ↦
    ‖(E n (γ₂ n) - B γ₂ * E n (γ₂ n)) (eCode.symm c₀).1‖ < 1 / 100
  let Z : ℕ → Prop := fun c₀ ↦ ‖(B γ₁ * B γ₂) (eCode.symm c₀).1‖ ≤ 1 / 100
  have hSymm_c : ∀ (n : ℕ) (α : OmegaTwoIdx M) (l : ℕ),
      (eCode.symm (c n α l)).1 = vSeq n α l := fun n α l ↦ by
    dsimp [c]
    simp
  have hU₁ : ∀ n l : ℕ, 99 < l → U₁ n (c n (γ₁ n) l) := by
    intro n l hl
    dsimp [U₁]
    rw [hSymm_c]
    have hlow := hvNorm n (γ₁ n) l
    have hl100 : (100 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have h1 : (1 : ℝ) / ((l : ℝ) + 1) < 1 / 100 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith
  have hU₂ : ∀ n l : ℕ, 99 < l → U₂ n (c n (γ₂ n) l) := by
    intro n l hl
    dsimp [U₂]
    rw [hSymm_c]
    have hlow := hvNorm n (γ₂ n) l
    have hl100 : (100 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have h1 : (1 : ℝ) / ((l : ℝ) + 1) < 1 / 100 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith
  have hW₁ : ∀ n l : ℕ, hOfSeq γ₁ n ≤ l → W₁ n (c n (γ₁ n) l) := by
    intro n l hl
    dsimp [W₁]
    rw [hSymm_c]
    have hle_k := (Classical.choose_spec (hModK γ₁ n)) (hvVery n (γ₁ n)) 100 l hl
    have hlt : (1 / ((100 : ℕ) + 1 : ℝ)) < 1 / 100 := by norm_num
    exact hle_k.trans_lt hlt
  have hW₂ : ∀ n l : ℕ, hOfSeq γ₂ n ≤ l → W₂ n (c n (γ₂ n) l) := by
    intro n l hl
    dsimp [W₂]
    rw [hSymm_c]
    have hle_k := (Classical.choose_spec (hModK γ₂ n)) (hvVery n (γ₂ n)) 100 l hl
    have hlt : (1 / ((100 : ℕ) + 1 : ℝ)) < 1 / 100 := by norm_num
    exact hle_k.trans_lt hlt
  have hZ : ∀ n l : ℕ, m ≤ l → Z (c n (γ₁ n) l) := by
    intro n l hl
    dsimp [Z]
    rw [hSymm_c]
    have hle_k := hf_BB (hvVery n (γ₁ n)) 99 l hl
    simpa only [Nat.cast_ofNat, show (99 : ℝ) + 1 = 100 by norm_num] using hle_k
  obtain ⟨n, c₀, hu₁, hu₂, hw₁, hw₂, hz⟩ := hComb m U₁ U₂ W₁ W₂ Z hU₁ hU₂ hW₁ hW₂ hZ
  exact false_of_proj_compact_estimates
    (hE_proj n (γ₁ n)) (hE_proj n (γ₂ n)) (hB_proj γ₁) (hB_proj γ₂)
    (FinOneSqrtRat.norm_eq_one (eCode.symm c₀).2)
    hu₁ hu₂ hw₁ hw₂ hz

/-- **Theorem `\label{theorem_embedding_calkin}`**: in the Cohen model (`ZFClass.IsCohenModel`),
there is no injective non-unital $*$-algebra homomorphism from $(c_0(2^{\aleph_0}))^{\mathbb{N}}$
into the Calkin algebra $\mathcal{Q}(\ell_2)$. -/
theorem no_emb_c0ContinuumProd_calkin (hCohen : ZFClass.IsCohenModel.{w}) :
    ¬ ∃ T : lp (fun _ : ℕ ↦ c0 Cardinal.continuum.{0}.out) ⊤ →⋆ₙₐ[ℂ]
      ContinuousLinearMap.CalkinAlgebra ℂ L2,
      Function.Injective T := by
  classical
  rintro ⟨T, hT_inj⟩
  obtain ⟨M, G, hExt, hUniv⟩ := ZFClass.isCohenModel_iff.mp hCohen
  have ⟨_, hmk, hcont⟩ := modelOmegaTwo_eq_aleph_two_of_cohenExtension_univ hExt hUniv
  have hcont0 : Cardinal.continuum.{0} = Cardinal.aleph.{0} 2 := by
    apply Cardinal.lift_inj.{0, w}.mp
    simpa [Cardinal.lift_continuum, Cardinal.lift_aleph] using hcont
  have hcard :
      Cardinal.lift.{0, w + 1} (Cardinal.mk (OmegaTwoIdx M)) =
        Cardinal.lift.{w + 1, 0} (Cardinal.mk Cardinal.continuum.{0}.out) := by
    rw [hmk, Cardinal.mk_out, hcont0, Cardinal.lift_aleph, Cardinal.lift_aleph]
    simp
  obtain ⟨e⟩ := Cardinal.lift_mk_eq.mp hcard
  let T' : lp (fun _ : ℕ ↦ c0 (OmegaTwoIdx M)) ⊤ →⋆ₙₐ[ℂ]
      ContinuousLinearMap.CalkinAlgebra ℂ L2 :=
    T.comp (lpC0EquivOfEquiv e).toNonUnitalStarAlgHom
  have hT'_inj : Function.Injective T' :=
    hT_inj.comp (lpC0EquivOfEquiv e).injective
  have hE_ex : ∀ (n : ℕ) (α : OmegaTwoIdx M),
      ∃ E : L2 →L[ℂ] L2, IsStarProjection E ∧
        ContinuousLinearMap.calkinMk ℂ L2 E = T' (chiNat n α) :=
    fun n α ↦ exists_isStarProjection_calkinMk_eq
      (isStarProjection_map T' (isStarProjection_chiNat n α))
  have hB_ex : ∀ γ : ℕ → OmegaTwoIdx M,
      ∃ B : L2 →L[ℂ] L2, IsStarProjection B ∧
        ContinuousLinearMap.calkinMk ℂ L2 B = T' (chiFun γ) :=
    fun γ ↦ exists_isStarProjection_calkinMk_eq
      (isStarProjection_map T' (isStarProjection_chiFun γ))
  let E : ℕ → OmegaTwoIdx M → L2 →L[ℂ] L2 := fun n α ↦ Classical.choose (hE_ex n α)
  let B : (ℕ → OmegaTwoIdx M) → L2 →L[ℂ] L2 := fun γ ↦ Classical.choose (hB_ex γ)
  have hE_proj : ∀ n α, IsStarProjection (E n α) :=
    fun n α ↦ (Classical.choose_spec (hE_ex n α)).1
  have hE_mk : ∀ n α, ContinuousLinearMap.calkinMk ℂ L2 (E n α) = T' (chiNat n α) :=
    fun n α ↦ (Classical.choose_spec (hE_ex n α)).2
  have hB_proj : ∀ γ, IsStarProjection (B γ) :=
    fun γ ↦ (Classical.choose_spec (hB_ex γ)).1
  have hB_mk : ∀ γ, ContinuousLinearMap.calkinMk ℂ L2 (B γ) = T' (chiFun γ) :=
    fun γ ↦ (Classical.choose_spec (hB_ex γ)).2
  have hE_nc : ∀ n α, E n α ∉ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2 := by
    intro n α hmem
    have h0 : ContinuousLinearMap.calkinMk ℂ L2 (E n α) = 0 := by
      rw [ContinuousLinearMap.calkinMk_eq_quotientMk, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
      exact hmem
    rw [hE_mk, ← map_zero T'] at h0
    have hchi0 : chiNat n α = 0 := hT'_inj h0
    have hval := congrArg (fun x : lp (fun _ : ℕ ↦ c0 (OmegaTwoIdx M)) ⊤ ↦ x n α) hchi0
    simp [chiNat_apply, c0Proj_apply] at hval
  have hle : ∀ γ n, E n (γ n) ≤^K B γ := by
    intro γ n
    rw [essentialProjLe_iff_calkinMk_mul_eq, hB_mk, hE_mk, ← map_mul]
    have hprojLe : projLe (chiNat n (γ n)) (chiFun γ) := chiNat_projLe_chiFun rfl
    have hmul : chiFun γ * chiNat n (γ n) = chiNat n (γ n) := hprojLe
    rw [hmul]
  obtain ⟨γ₁, γ₂, _, hdisj, hnc⟩ :=
    exists_disjoint_noncompact_prod hExt hUniv E B hE_proj hE_nc hB_proj hle
  apply hnc
  rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← ContinuousLinearMap.calkinMk_eq_quotientMk]
  rw [← ContinuousLinearMap.calkinStarAlgHom_apply, map_mul,
    ContinuousLinearMap.calkinStarAlgHom_apply, ContinuousLinearMap.calkinStarAlgHom_apply,
    hB_mk γ₁, hB_mk γ₂, ← map_mul, chiFun_mul_chiFun_eq_zero hdisj, map_zero]

end MainNonCompactSection3

end Papers.arxiv_2412_11191
