module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "On Uniform Functions on Configuration Spaces of Large Scale
Interacting Systems", arXiv:2408.12886, https://arxiv.org/abs/2408.12886,
DOI: 10.30757/ALEA.v23-25. Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_12886.BaseIndependence

/-!
# Canonical Base-State Independence Isomorphisms

Proves functorial composition `changeBase_comp` and `changeBase_self`, promotes the base-state
change maps to $\mathbb{R}$-linear isomorphisms `changeBaseEquiv` (Proposition `prop: independent`)
and `changeBaseModConstEquiv` (Corollary `cor: independent`), and verifies that
`changeBaseModConstEquiv` acts as the identity on local functions $C^0_{\mathrm{loc}}(S^X)$,
following Section 2 of Bannai and Sasada, *On Uniform Functions on Configuration Spaces of Large
Scale Interacting Systems*.

## Main declarations

- `Papers.arxiv_2408_12886.changeBase`, `Papers.arxiv_2408_12886.changeBase_comp`,
  `Papers.arxiv_2408_12886.changeBaseEquiv`,
  `Papers.arxiv_2408_12886.changeBaseEquiv_apply_local`: base-state independence isomorphism
  $C_{\mathrm{unif}}(S^X_{s_0}) \simeq_{\mathbb{R}} C_{\mathrm{unif}}(S^X_{s_1})$
  (Proposition `prop: independent`).
- `Papers.arxiv_2408_12886.changeBaseModConst`,
  `Papers.arxiv_2408_12886.changeBaseModConst_comp`,
  `Papers.arxiv_2408_12886.changeBaseModConstEquiv`,
  `Papers.arxiv_2408_12886.changeBaseModConstEquiv_apply_local`,
  `Papers.arxiv_2408_12886.changeBaseModConstEquiv_localModConstToUniform`: base-state
  independence isomorphism $C^0_{\mathrm{unif}}(S^X_{s_0}) \simeq_{\mathbb{R}}
  C^0_{\mathrm{unif}}(S^X_{s_1})$ acting as the identity on $C^0_{\mathrm{loc}}(S^X)$
  (Corollary `cor: independent`).

## Source correspondence

All references are to `_UniformFunctions_v1.6.tex`
(`arXiv:2408.12886`, Section 2):
- `\label{prop: independent}`: `changeBaseFun_comp`, `changeBase`, `changeBase_comp`,
  `changeBaseEquiv`, `changeBaseEquiv_apply_local`.
- `\label{cor: independent}`: `changeBaseModConst`, `changeBaseModConstEquiv`,
  `changeBaseModConstEquiv_apply_local`, `changeBaseModConstEquiv_localModConstToUniform`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_12886

open Finset Function Set

section BaseStateIsomorphism

variable {S X : Type*}

/-- Composition identity on a single exact-support block: if $g \in C_\Lambda(S^X_{s_0})$
and $\Lambda'' \neq \emptyset$, then expanding $\mathrm{embed}_{s_0}^{s_1}(g)$ in base $s_1$ and
re-expanding each block $\Lambda'' \subseteq \Lambda' \subseteq \Lambda$ in base $s_2$ recovers
the $\Lambda''$-component of $\mathrm{embed}_{s_0}^{s_2}(g)$. -/
private theorem sum_exactSupportComponent_embed_comp [DecidableEq X] (s₀ s₁ s₂ : S)
    {Λ Λ'' : Finset X} (_hne : Λ''.Nonempty) (_hsub : Λ'' ⊆ Λ)
    {g : FiniteSupportConfig S X s₀ → ℝ} (hg : IsExactSupport s₀ Λ g) :
    ∑ Λ' ∈ Λ.powerset.filter (fun Λ' ↦ Λ'' ⊆ Λ'),
      exactSupportComponent s₂
        (embedLocalToBase s₁ s₂ Λ'
          (exactSupportComponent s₁ (embedLocalToBase s₀ s₁ Λ g) Λ')) Λ'' =
      exactSupportComponent s₂ (embedLocalToBase s₀ s₂ Λ g) Λ'' := by
  classical
  have hsum_all :
      ∑ Λ' ∈ Λ.powerset.filter (fun Λ' ↦ Λ'' ⊆ Λ'),
        exactSupportComponent s₂
          (embedLocalToBase s₁ s₂ Λ'
            (exactSupportComponent s₁ (embedLocalToBase s₀ s₁ Λ g) Λ')) Λ'' =
      ∑ Λ' ∈ Λ.powerset,
        exactSupportComponent s₂
          (embedLocalToBase s₁ s₂ Λ'
            (exactSupportComponent s₁ (embedLocalToBase s₀ s₁ Λ g) Λ')) Λ'' := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro Λ' hΛ' hnot
    simp only [Finset.mem_filter, hΛ', true_and] at hnot
    exact exactSupportComponent_eq_zero_of_isFiniteLocalOn
      (embedLocalToBase_isFiniteLocalOn s₁ s₂ Λ' _) hnot
  rw [hsum_all]
  have hlin :
      ∑ Λ' ∈ Λ.powerset,
        exactSupportComponent s₂
          (embedLocalToBase s₁ s₂ Λ'
            (exactSupportComponent s₁ (embedLocalToBase s₀ s₁ Λ g) Λ')) Λ'' =
      exactSupportComponent s₂
        (∑ Λ' ∈ Λ.powerset,
          embedLocalToBase s₁ s₂ Λ'
            (exactSupportComponent s₁ (embedLocalToBase s₀ s₁ Λ g) Λ')) Λ'' := by
    change ∑ Λ' ∈ Λ.powerset,
        exactSupportComponentLinear s₂ Λ''
          (embedLocalToBase s₁ s₂ Λ'
            (exactSupportComponent s₁ (embedLocalToBase s₀ s₁ Λ g) Λ')) =
      exactSupportComponentLinear s₂ Λ''
        (∑ Λ' ∈ Λ.powerset,
          embedLocalToBase s₁ s₂ Λ'
            (exactSupportComponent s₁ (embedLocalToBase s₀ s₁ Λ g) Λ'))
    rw [map_sum]
  rw [hlin]
  have hcollapse :
      ∑ Λ' ∈ Λ.powerset,
        embedLocalToBase s₁ s₂ Λ'
          (exactSupportComponent s₁ (embedLocalToBase s₀ s₁ Λ g) Λ') =
      embedLocalToBase s₀ s₂ Λ g := by
    have hstep : ∀ Λ' ∈ Λ.powerset,
        embedLocalToBase s₁ s₂ Λ'
          (exactSupportComponent s₁ (embedLocalToBase s₀ s₁ Λ g) Λ') =
        embedLocalToBase s₁ s₂ Λ
          (exactSupportComponent s₁ (embedLocalToBase s₀ s₁ Λ g) Λ') := by
      intro Λ' hΛ'
      ext η
      simp only [embedLocalToBase_def]
      apply (exactSupportComponent_isExactSupport s₁ _ Λ').1
      intro x hx
      have hxΛ' : x ∈ (Λ' : Set X) := hx
      have hxΛ : x ∈ (Λ : Set X) := Finset.mem_powerset.mp hΛ' hx
      simp [hxΛ', hxΛ]
    rw [Finset.sum_congr rfl hstep]
    have hsum_op := sum_exactSupportComponent_eq_restrictOp s₁ (embedLocalToBase s₀ s₁ Λ g) Λ
    rw [restrictOp_eq_self_of_isFiniteLocalOn (embedLocalToBase_isFiniteLocalOn s₀ s₁ Λ g)]
      at hsum_op
    have heq :
        ∑ Λ' ∈ Λ.powerset,
          embedLocalToBase s₁ s₂ Λ
            (exactSupportComponent s₁ (embedLocalToBase s₀ s₁ Λ g) Λ') =
          embedLocalToBase s₁ s₂ Λ (embedLocalToBase s₀ s₁ Λ g) := by
      ext η
      simp only [Finset.sum_apply, embedLocalToBase_def]
      have hsum_val := congrFun hsum_op (restrictFinsetToFinite s₁ Λ η.1)
      simp only [Finset.sum_apply] at hsum_val
      exact hsum_val
    rw [heq, embedLocalToBase_comp hg.1]
  rw [hcollapse]

/-- Composition identity `u''(u'(f)) = u''₀(f)` from Proposition `prop: independent`:
for any `s₀ s₁ s₂ : S` and `f ∈ C_unif(S^X_{s₀})`,
`changeBaseFun D s₁ s₂ (changeBaseFun D s₀ s₁ f) = changeBaseFun D s₀ s₂ f`. -/
theorem changeBaseFun_comp {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ s₂ : S) {f : FiniteSupportConfig S X s₀ → ℝ} (hf : IsUniform D f) :
    changeBaseFun D s₁ s₂ (changeBaseFun D s₀ s₁ f) = changeBaseFun D s₀ s₂ f := by
  classical
  obtain ⟨k, hk, hfk⟩ := (isUniform_iff_nat D f).mp hf
  have h1_comp : ∀ Λ', exactSupportComponent s₁ (changeBaseFun D s₀ s₁ f) Λ' =
      changeBaseComponent D s₀ s₁ f k Λ' :=
    changeBaseFun_exactSupportComponent hD s₀ s₁ hk hfk
  have h1_cut : ∀ Λ', k < setDiam D Λ' →
      exactSupportComponent s₁ (changeBaseFun D s₀ s₁ f) Λ' = 0 := by
    intro Λ' hΛ'
    rw [h1_comp]
    exact changeBaseComponent_eq_zero_of_gt hD s₀ s₁ f k hΛ'
  rw [changeBaseFun_eq_exactSupportSum hD s₁ s₂ hk h1_cut,
    changeBaseFun_eq_exactSupportSum hD s₀ s₂ hk hfk]
  congr 1
  funext Λ''
  by_cases hne : Λ''.Nonempty
  · rw [changeBaseComponent_nonempty_eq_sum_finset hD s₁ s₂ _ k hne,
      changeBaseComponent_nonempty_eq_sum_finset hD s₀ s₂ _ k hne]
    let F := containingBoundedFinsets hD k hne
    have hstep1 :
        ∑ Λ' ∈ F,
          exactSupportComponent s₂
            (embedLocalToBase s₁ s₂ Λ'
              (exactSupportComponent s₁ (changeBaseFun D s₀ s₁ f) Λ')) Λ'' =
        ∑ Λ' ∈ F,
          ∑ Λ ∈ F,
            if Λ' ⊆ Λ then
              exactSupportComponent s₂
                (embedLocalToBase s₁ s₂ Λ'
                  (exactSupportComponent s₁
                    (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f Λ)) Λ')) Λ''
            else 0 := by
      refine Finset.sum_congr rfl fun Λ' hΛ' ↦ ?_
      have hsub'' : Λ'' ⊆ Λ' := ((mem_containingBoundedFinsets_iff hD k hne Λ').mp hΛ').1
      have hne' : Λ'.Nonempty := hne.mono hsub''
      rw [h1_comp Λ', changeBaseComponent_nonempty_eq_sum s₀ s₁ f k hne' F (fun Λ h ↦ by
        exact (mem_containingBoundedFinsets_iff hD k hne Λ).mpr ⟨hsub''.trans h.1, h.2⟩)]
      let G : Finset X → FiniteSupportConfig S X s₁ → ℝ := fun Λ ↦
        @ite _ (Λ' ⊆ Λ ∧ setDiam D Λ ≤ k) (Classical.propDecidable _)
          (exactSupportComponent s₁ (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f Λ)) Λ')
          0
      have hswap_in :
          embedLocalToBase s₁ s₂ Λ' (∑ Λ ∈ F, G Λ) =
            ∑ Λ ∈ F, embedLocalToBase s₁ s₂ Λ' (G Λ) := by
        ext η
        simp [embedLocalToBase_def, Finset.sum_apply]
      change exactSupportComponentLinear s₂ Λ''
          (embedLocalToBase s₁ s₂ Λ' (∑ Λ ∈ F, G Λ)) = _
      rw [hswap_in, map_sum]
      simp only [exactSupportComponentLinear_apply]
      refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
      have hdiam : setDiam D Λ ≤ k := ((mem_containingBoundedFinsets_iff hD k hne Λ).mp hΛ).2
      by_cases hsub : Λ' ⊆ Λ
      · simp [G, hsub, hdiam]
      · have hzero : G Λ = 0 := by simp [G, hsub]
        have he0 : embedLocalToBase s₁ s₂ Λ' (0 : FiniteSupportConfig S X s₁ → ℝ) = 0 := rfl
        simp [hsub, hzero, he0]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
    have hsub'' : Λ'' ⊆ Λ := ((mem_containingBoundedFinsets_iff hD k hne Λ).mp hΛ).1
    have hdiam : setDiam D Λ ≤ k := ((mem_containingBoundedFinsets_iff hD k hne Λ).mp hΛ).2
    have hfilt_eq :
        F.filter (fun Λ' ↦ Λ' ⊆ Λ) = Λ.powerset.filter (fun Λ' ↦ Λ'' ⊆ Λ') := by
      ext Λ'
      simp only [F, Finset.mem_filter, Finset.mem_powerset,
        mem_containingBoundedFinsets_iff hD k hne]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        have hle : setDiam D Λ' ≤ setDiam D Λ := by
          rw [← Nat.cast_le (α := ℕ∞), natCast_setDiam_eq_setEdiam hD.isStronglyConnected,
            natCast_setDiam_eq_setEdiam hD.isStronglyConnected]
          exact setEdiam_mono h1
        exact ⟨⟨h2, hle.trans hdiam⟩, h1⟩
    rw [← Finset.sum_filter, hfilt_eq]
    exact sum_exactSupportComponent_embed_comp s₀ s₁ s₂ hne hsub''
      (exactSupportComponent_isExactSupport s₀ f Λ)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    ext η
    simp [changeBaseFun_apply_base hD s₀ s₁ hf]

/-- In particular, `changeBaseFun D s₀ s₀ f = f` for any `f ∈ C_unif(S^X_{s₀})`. -/
theorem changeBaseFun_self {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) {f : FiniteSupportConfig S X s₀ → ℝ} (hf : IsUniform D f) :
    changeBaseFun D s₀ s₀ f = f := by
  classical
  obtain ⟨k, hk, hfk⟩ := (isUniform_iff_nat D f).mp hf
  rw [changeBaseFun_eq_exactSupportSum hD s₀ s₀ hk hfk]
  have hcomp : ∀ Λ', changeBaseComponent D s₀ s₀ f k Λ' = exactSupportComponent s₀ f Λ' := by
    intro Λ'
    by_cases hne : Λ'.Nonempty
    · rw [changeBaseComponent_nonempty_eq_sum_finset hD s₀ s₀ f k hne]
      let F := containingBoundedFinsets hD k hne
      have hterm : ∀ Λ ∈ F,
          exactSupportComponent s₀
            (embedLocalToBase s₀ s₀ Λ (exactSupportComponent s₀ f Λ)) Λ' =
          if Λ = Λ' then exactSupportComponent s₀ f Λ' else 0 := by
        intro Λ _
        rw [embedLocalToBase_self (exactSupportComponent_isExactSupport s₀ f Λ).1]
        rw [exactSupportComponent_of_isExactSupport
          (exactSupportComponent_isExactSupport s₀ f Λ) Λ']
        by_cases heq : Λ' = Λ
        · subst heq
          simp
        · simp [heq, Ne.symm heq]
      rw [Finset.sum_congr rfl hterm]
      by_cases hmem : Λ' ∈ F
      · rw [Finset.sum_ite_eq' F Λ', ite_eq_left hmem]
      · have hgt : k < setDiam D Λ' := by
          have := (mem_containingBoundedFinsets_iff hD k hne Λ').not.mp hmem
          push Not at this
          exact this Finset.Subset.rfl
        rw [Finset.sum_ite_eq' F Λ', ite_eq_right hmem, (hfk Λ' hgt).symm]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      ext η
      simp
  rw [show exactSupportSum (changeBaseComponent D s₀ s₀ f k) =
      exactSupportSum (exactSupportComponent s₀ f) from by
    congr 1; funext Λ'; exact hcomp Λ']
  exact exactSupportSum_component s₀ f

/-- The canonical $\mathbb{R}$-linear map $u' : C_{\mathrm{unif}}(S^X_{s_0}) \to
C_{\mathrm{unif}}(S^X_{s_1})$. -/
noncomputable def changeBase {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) : uniformFunctions S X D s₀ →ₗ[ℝ] uniformFunctions S X D s₁ where
  toFun f := ⟨changeBaseFun D s₀ s₁ f.1, changeBaseFun_isUniform hD s₀ s₁ f.1⟩
  map_add' f g := Subtype.ext (changeBaseFun_add hD s₀ s₁ f.2 g.2)
  map_smul' c f := Subtype.ext (changeBaseFun_smul hD s₀ s₁ c f.2)

@[simp]
theorem changeBase_apply_coe {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) (f : uniformFunctions S X D s₀) :
    ((changeBase hD s₀ s₁ f : uniformFunctions S X D s₁) : FiniteSupportConfig S X s₁ → ℝ) =
      changeBaseFun D s₀ s₁ f.1 := rfl

theorem changeBase_comp {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ s₂ : S) (f : uniformFunctions S X D s₀) :
    changeBase hD s₁ s₂ (changeBase hD s₀ s₁ f) = changeBase hD s₀ s₂ f :=
  Subtype.ext (changeBaseFun_comp hD s₀ s₁ s₂ f.2)

@[simp]
theorem changeBase_self {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) (f : uniformFunctions S X D s₀) :
    changeBase hD s₀ s₀ f = f :=
  Subtype.ext (changeBaseFun_self hD s₀ f.2)

/-- Proposition `prop: independent`: Canonical $\mathbb{R}$-linear isomorphism
$C_{\mathrm{unif}}(S^X_{s_0}) \simeq_{\mathbb{R}} C_{\mathrm{unif}}(S^X_{s_1})$ whose
restriction to local functions is $f \mapsto f + (f(\star_{s_0}) - f(\star_{s_1}))$. -/
noncomputable def changeBaseEquiv {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) : uniformFunctions S X D s₀ ≃ₗ[ℝ] uniformFunctions S X D s₁ where
  toLinearMap := changeBase hD s₀ s₁
  invFun := changeBase hD s₁ s₀
  left_inv f := by simp [changeBase_comp]
  right_inv f := by simp [changeBase_comp]

@[simp]
theorem changeBaseEquiv_apply {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) (f : uniformFunctions S X D s₀) :
    changeBaseEquiv hD s₀ s₁ f = changeBase hD s₀ s₁ f := rfl

@[simp]
theorem changeBaseEquiv_symm_apply {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) (f : uniformFunctions S X D s₁) :
    (changeBaseEquiv hD s₀ s₁).symm f = changeBase hD s₁ s₀ f := rfl

theorem changeBaseEquiv_apply_local {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) {f : Config S X → ℝ} (hf : IsLocal f) :
    ((changeBaseEquiv hD s₀ s₁
      ⟨restrictToFiniteConfig s₀ f, hf.isUniform hD.isStronglyConnected s₀⟩ :
        uniformFunctions S X D s₁) : FiniteSupportConfig S X s₁ → ℝ) =
      restrictToFiniteConfig s₁ f + fun _ ↦ f (baseConfig s₀) - f (baseConfig s₁) :=
  changeBaseFun_apply_local hD s₀ s₁ hf

theorem changeBase_maps_const {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) (f : uniformFunctions S X D s₀)
    (hf : f ∈ constUniformSubmodule S X D s₀) :
    changeBase hD s₀ s₁ f ∈ constUniformSubmodule S X D s₁ := by
  rw [mem_constUniformSubmodule_iff] at hf ⊢
  rcases hf with ⟨c, hc⟩
  have hloc : IsLocal (fun _ : Config S X ↦ c) := isLocal_const c
  have hfeq : f = ⟨restrictToFiniteConfig s₀ (fun _ ↦ c),
      hloc.isUniform hD.isStronglyConnected s₀⟩ := Subtype.ext hc
  rw [hfeq]
  have happly := changeBaseFun_apply_local hD s₀ s₁ hloc
  refine ⟨c, ?_⟩
  change changeBaseFun D s₀ s₁ (restrictToFiniteConfig s₀ (fun _ ↦ c)) = fun _ ↦ c
  rw [happly]
  ext η
  simp

/-- Canonical $\mathbb{R}$-linear map $C^0_{\mathrm{unif}}(S^X_{s_0}) \to
C^0_{\mathrm{unif}}(S^X_{s_1})$. -/
noncomputable def changeBaseModConst {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) : UniformFunctionsModConst S X D s₀ →ₗ[ℝ] UniformFunctionsModConst S X D s₁ :=
  Submodule.mapQ (constUniformSubmodule S X D s₀) (constUniformSubmodule S X D s₁)
    (changeBase hD s₀ s₁) (fun _ hf ↦ changeBase_maps_const hD s₀ s₁ _ hf)

@[simp]
theorem changeBaseModConst_mk {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) (f : uniformFunctions S X D s₀) :
    changeBaseModConst hD s₀ s₁ (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (changeBase hD s₀ s₁ f) := rfl

theorem changeBaseModConst_comp {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ s₂ : S) (F : UniformFunctionsModConst S X D s₀) :
    changeBaseModConst hD s₁ s₂ (changeBaseModConst hD s₀ s₁ F) =
      changeBaseModConst hD s₀ s₂ F := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ F
  simp [changeBase_comp]

@[simp]
theorem changeBaseModConst_self {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) (F : UniformFunctionsModConst S X D s₀) :
    changeBaseModConst hD s₀ s₀ F = F := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ F
  simp

/-- Corollary `cor: independent`: Canonical $\mathbb{R}$-linear isomorphism
$C^0_{\mathrm{unif}}(S^X_{s_0}) \simeq_{\mathbb{R}} C^0_{\mathrm{unif}}(S^X_{s_1})$ whose
restriction to $C^0_{\mathrm{loc}}(S^X)$ is the identity map. -/
noncomputable def changeBaseModConstEquiv {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) : UniformFunctionsModConst S X D s₀ ≃ₗ[ℝ] UniformFunctionsModConst S X D s₁ where
  toLinearMap := changeBaseModConst hD s₀ s₁
  invFun := changeBaseModConst hD s₁ s₀
  left_inv F := changeBaseModConst_comp hD s₀ s₁ s₀ F |>.trans (changeBaseModConst_self hD s₀ F)
  right_inv F := changeBaseModConst_comp hD s₁ s₀ s₁ F |>.trans (changeBaseModConst_self hD s₁ F)

@[simp]
theorem changeBaseModConstEquiv_apply {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) (F : UniformFunctionsModConst S X D s₀) :
    changeBaseModConstEquiv hD s₀ s₁ F = changeBaseModConst hD s₀ s₁ F := rfl

@[simp]
theorem changeBaseModConstEquiv_symm_apply {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) (F : UniformFunctionsModConst S X D s₁) :
    (changeBaseModConstEquiv hD s₀ s₁).symm F = changeBaseModConst hD s₁ s₀ F := rfl

/-- On local functions modulo constants, `changeBaseModConstEquiv` acts as the identity. -/
theorem changeBaseModConstEquiv_apply_local {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) {f : Config S X → ℝ} (hf : IsLocal f) :
    changeBaseModConstEquiv hD s₀ s₁
      (Submodule.Quotient.mk
        ⟨restrictToFiniteConfig s₀ f, hf.isUniform hD.isStronglyConnected s₀⟩) =
      Submodule.Quotient.mk
        ⟨restrictToFiniteConfig s₁ f, hf.isUniform hD.isStronglyConnected s₁⟩ := by
  simp only [changeBaseModConstEquiv_apply, changeBaseModConst_mk, Submodule.Quotient.eq,
    mem_constUniformSubmodule_iff]
  refine ⟨f (baseConfig s₀) - f (baseConfig s₁), ?_⟩
  ext η
  have h := congrFun (changeBaseFun_apply_local hD s₀ s₁ hf) η
  simp only [Submodule.coe_sub, Pi.sub_apply, changeBase_apply_coe] at h ⊢
  rw [h]
  simp

/-- `changeBaseModConstEquiv` commutes with the canonical embedding
`localModConstToUniform : C^0_loc(S^X) →ₗ[ℝ] C^0_unif(S^X_*)`. -/
theorem changeBaseModConstEquiv_localModConstToUniform {D : Digraph X}
    (hD : IsConnectedLocallyFinite D) (s₀ s₁ : S) (F : LocalFunctionsModConst S X) :
    changeBaseModConstEquiv hD s₀ s₁ (localModConstToUniform D hD.isStronglyConnected s₀ F) =
      localModConstToUniform D hD.isStronglyConnected s₁ F := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ F
  exact changeBaseModConstEquiv_apply_local hD s₀ s₁ f.2

end BaseStateIsomorphism

end Papers.arxiv_2408_12886
