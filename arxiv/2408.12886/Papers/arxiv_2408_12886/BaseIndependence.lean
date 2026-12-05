module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "On Uniform Functions on Configuration Spaces of Large Scale
Interacting Systems", arXiv:2408.12886, https://arxiv.org/abs/2408.12886,
DOI: 10.30757/ALEA.v23-25. Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_12886.UniformFunctions

/-!
# Base-State Transfer Blocks for Uniform Functions

Constructs the exact-support base-state transfer blocks `changeBaseComponent` (`eq:sd`) and the
base-state transfer map `changeBaseFun : C_unif(S^X_{s₀}) → C_unif(S^X_{s₁})` (`eq: A`), proving
uniformity, linearity, and explicit action on local functions, following Section 2 of Bannai and
Sasada, *On Uniform Functions on Configuration Spaces of Large Scale Interacting Systems*.

## Main declarations

- `Papers.arxiv_2408_12886.embedLocalToBase`,
  `Papers.arxiv_2408_12886.changeBaseComponent`,
  `Papers.arxiv_2408_12886.containingBoundedFinsets`: exact-support base-state transfer blocks.
- `Papers.arxiv_2408_12886.changeBaseFun`,
  `Papers.arxiv_2408_12886.changeBaseFun_isUniform`,
  `Papers.arxiv_2408_12886.changeBaseFun_apply_local`: base-state transfer map
  $u' : C_{\mathrm{unif}}(S^X_{s_0}) \to C_{\mathrm{unif}}(S^X_{s_1})$ and its explicit formula on
  local functions.

## Source correspondence

All references are to `_UniformFunctions_v1.6.tex`
(`arXiv:2408.12886`, Section 2):
- `\label{eq:sd}`: `embedLocalToBase`, `changeBaseComponent`.
- `\label{eq: A}`: `changeBaseFun`, `changeBaseFun_eq_exactSupportSum`,
  `changeBaseFun_isUniform`, `changeBaseFun_apply_local`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_12886

open Finset Function Set

section BaseStateTransfer

variable {S X : Type*}

/-- Embed a function $g \in C(S^\Lambda)$ (viewed on $S^X_{s_0}$) into $C(S^X_{s_1})$ via
$\eta \mapsto g(\eta|_\Lambda)$ where coordinates outside $\Lambda$ are set to $s_0$. -/
noncomputable def embedLocalToBase (s₀ s₁ : S) (Λ : Finset X)
    (g : FiniteSupportConfig S X s₀ → ℝ) : FiniteSupportConfig S X s₁ → ℝ :=
  restrictToFiniteConfig s₁ (extendLocalToConfig Λ g)

/-- Definitional unfolding of `embedLocalToBase`. -/
lemma embedLocalToBase_def (s₀ s₁ : S) (Λ : Finset X)
    (g : FiniteSupportConfig S X s₀ → ℝ) (η : FiniteSupportConfig S X s₁) :
    embedLocalToBase s₀ s₁ Λ g η = g (restrictFinsetToFinite s₀ Λ η.1) := rfl

theorem embedLocalToBase_isFiniteLocalOn (s₀ s₁ : S) (Λ : Finset X)
    (g : FiniteSupportConfig S X s₀ → ℝ) :
    IsFiniteLocalOn (Λ : Set X) (embedLocalToBase s₀ s₁ Λ g) :=
  (extendLocalToConfig_isLocalOn Λ g).restrictToFiniteConfig

theorem embedLocalToBase_add (s₀ s₁ : S) (Λ : Finset X)
    (g₁ g₂ : FiniteSupportConfig S X s₀ → ℝ) :
    embedLocalToBase s₀ s₁ Λ (g₁ + g₂) =
      embedLocalToBase s₀ s₁ Λ g₁ + embedLocalToBase s₀ s₁ Λ g₂ := rfl

theorem embedLocalToBase_smul (s₀ s₁ : S) (Λ : Finset X) (c : ℝ)
    (g : FiniteSupportConfig S X s₀ → ℝ) :
    embedLocalToBase s₀ s₁ Λ (c • g) = c • embedLocalToBase s₀ s₁ Λ g := rfl

theorem embedLocalToBase_self {s₀ : S} {Λ : Finset X}
    {g : FiniteSupportConfig S X s₀ → ℝ} (hg : IsFiniteLocalOn (Λ : Set X) g) :
    embedLocalToBase s₀ s₀ Λ g = g := by
  ext η
  exact extendLocalToConfig_apply_finite hg η

theorem embedLocalToBase_comp {s₀ s₁ s₂ : S} {Λ : Finset X}
    {g : FiniteSupportConfig S X s₀ → ℝ} (hg : IsFiniteLocalOn (Λ : Set X) g) :
    embedLocalToBase s₁ s₂ Λ (embedLocalToBase s₀ s₁ Λ g) =
      embedLocalToBase s₀ s₂ Λ g := by
  ext η
  simp only [embedLocalToBase_def]
  apply hg
  intro x hx
  have hx' : x ∈ (Λ : Set X) := hx
  simp [hx']

theorem embedLocalToBase_eq_restrictToFiniteConfig {s₀ s₁ : S} {Λ : Finset X}
    {f : Config S X → ℝ} (hf : IsLocalOn (Λ : Set X) f) :
    embedLocalToBase s₀ s₁ Λ (restrictToFiniteConfig s₀ f) = restrictToFiniteConfig s₁ f := by
  ext η
  simp only [embedLocalToBase_def, restrictToFiniteConfig_apply]
  apply hf
  intro x hx
  have hx' : x ∈ (Λ : Set X) := hx
  simp [hx']

/-- The base-state change component $f^{s_1}_{\Lambda'}$ in equation `eq:sd` for $\Lambda' \in
\mathrm{Finset}\, X$: equals $f(\star_{s_0})$ for $\Lambda' = \emptyset$, and for $\Lambda' \neq
\emptyset$ equals the finite sum over all $\Lambda \supseteq \Lambda'$ with $\mathrm{diam}(\Lambda)
\le k$ of $(f^{s_0}_\Lambda)^{s_1}_{\Lambda'}$. -/
noncomputable def changeBaseComponent (D : Digraph X) (s₀ s₁ : S)
    (f : FiniteSupportConfig S X s₀ → ℝ) (k : ℕ) (Λ' : Finset X) :
    FiniteSupportConfig S X s₁ → ℝ := by
  classical
  exact if Λ'.Nonempty then
    ∑' Λ : Finset X,
      if Λ' ⊆ Λ ∧ setDiam D Λ ≤ k then
        exactSupportComponent s₁ (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f Λ)) Λ'
      else 0
  else
    fun _ ↦ f (baseFiniteConfig s₀)

/-- Definitional unfolding of `changeBaseComponent`. -/
lemma changeBaseComponent_def (D : Digraph X) (s₀ s₁ : S)
    (f : FiniteSupportConfig S X s₀ → ℝ) (k : ℕ) (Λ' : Finset X) :
    changeBaseComponent D s₀ s₁ f k Λ' = by
      classical
      exact if Λ'.Nonempty then
        ∑' Λ : Finset X,
          if Λ' ⊆ Λ ∧ setDiam D Λ ≤ k then
            exactSupportComponent s₁ (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f Λ)) Λ'
          else 0
      else
        fun _ ↦ f (baseFiniteConfig s₀) := rfl

@[simp]
theorem changeBaseComponent_empty (D : Digraph X) (s₀ s₁ : S)
    (f : FiniteSupportConfig S X s₀ → ℝ) (k : ℕ) (η : FiniteSupportConfig S X s₁) :
    changeBaseComponent D s₀ s₁ f k ∅ η = f (baseFiniteConfig s₀) := by
  classical
  simp [changeBaseComponent_def]

/-- The finite set of subsets `Λ : Finset X` containing a nonempty `Λ'` and having
`setDiam D Λ ≤ k`. -/
noncomputable def containingBoundedFinsets {D : Digraph X}
    (hD : IsConnectedLocallyFinite D) (k : ℕ) {Λ' : Finset X} (hne : Λ'.Nonempty) :
    Finset (Finset X) :=
  ((finite_finsets_containing_of_setEdiam_le hD.isLocallyFinite hne k).subset
    (fun (Λ : Finset X) (h : Λ ∈ {Λ : Finset X | Λ' ⊆ Λ ∧ setDiam D Λ ≤ k}) ↦ by
      refine ⟨h.1, ?_⟩
      rw [← natCast_setDiam_eq_setEdiam hD.isStronglyConnected]
      exact Nat.cast_le.mpr h.2)).toFinset

@[simp]
theorem mem_containingBoundedFinsets_iff {D : Digraph X}
    (hD : IsConnectedLocallyFinite D) (k : ℕ) {Λ' : Finset X} (hne : Λ'.Nonempty) (Λ : Finset X) :
    Λ ∈ containingBoundedFinsets hD k hne ↔ Λ' ⊆ Λ ∧ setDiam D Λ ≤ k := by
  simp [containingBoundedFinsets]

theorem changeBaseComponent_nonempty_eq_sum {D : Digraph X}
    (s₀ s₁ : S) (f : FiniteSupportConfig S X s₀ → ℝ) (k : ℕ) {Λ' : Finset X}
    (hne : Λ'.Nonempty) (F : Finset (Finset X))
    (hF : ∀ Λ : Finset X, Λ' ⊆ Λ ∧ setDiam D Λ ≤ k → Λ ∈ F) :
    changeBaseComponent D s₀ s₁ f k Λ' =
      ∑ Λ ∈ F,
        @ite _ (Λ' ⊆ Λ ∧ setDiam D Λ ≤ k) (Classical.propDecidable _)
          (exactSupportComponent s₁ (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f Λ)) Λ')
          0 := by
  classical
  rw [changeBaseComponent_def, ite_eq_left hne]
  ext η
  rw [tsum_eq_sum (s := F)]
  · simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun Λ _ ↦ ?_
    split_ifs <;> rfl
  · intro Λ hnot
    split_ifs with h
    · exact False.elim (hnot (hF Λ h))
    · rfl

theorem changeBaseComponent_nonempty_eq_sum_finset {D : Digraph X}
    (hD : IsConnectedLocallyFinite D) (s₀ s₁ : S) (f : FiniteSupportConfig S X s₀ → ℝ) (k : ℕ)
    {Λ' : Finset X} (hne : Λ'.Nonempty) :
    changeBaseComponent D s₀ s₁ f k Λ' =
      ∑ Λ ∈ containingBoundedFinsets hD k hne,
        exactSupportComponent s₁ (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f Λ)) Λ' := by
  classical
  rw [changeBaseComponent_nonempty_eq_sum s₀ s₁ f k hne (containingBoundedFinsets hD k hne)
    (fun Λ h ↦ (mem_containingBoundedFinsets_iff hD k hne Λ).mpr h)]
  refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
  have hcond := (mem_containingBoundedFinsets_iff hD k hne Λ).mp hΛ
  simp [hcond]

theorem changeBaseComponent_isExactSupport {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) (f : FiniteSupportConfig S X s₀ → ℝ) (k : ℕ) (Λ' : Finset X) :
    IsExactSupport s₁ Λ' (changeBaseComponent D s₀ s₁ f k Λ') := by
  by_cases hne : Λ'.Nonempty
  · rw [changeBaseComponent_nonempty_eq_sum_finset hD s₀ s₁ f k hne]
    exact (exactSupportSubmodule S X s₁ Λ').sum_mem fun Λ _ ↦
      exactSupportComponent_isExactSupport s₁ _ Λ'
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    rw [show changeBaseComponent D s₀ s₁ f k ∅ = fun _ ↦ f (baseFiniteConfig s₀) from by
      ext η; simp]
    exact isExactSupport_empty_iff.mpr ⟨f (baseFiniteConfig s₀), rfl⟩

theorem changeBaseComponent_eq_zero_of_gt {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) (f : FiniteSupportConfig S X s₀ → ℝ) (k : ℕ) {Λ' : Finset X}
    (hk : k < setDiam D Λ') : changeBaseComponent D s₀ s₁ f k Λ' = 0 := by
  by_cases hne : Λ'.Nonempty
  · rw [changeBaseComponent_nonempty_eq_sum_finset hD s₀ s₁ f k hne]
    refine Finset.sum_eq_zero fun Λ hΛ ↦ ?_
    obtain ⟨hsub, hdiam⟩ := (mem_containingBoundedFinsets_iff hD k hne Λ).mp hΛ
    have hmono : setDiam D Λ' ≤ setDiam D Λ := by
      rw [← Nat.cast_le (α := ℕ∞), natCast_setDiam_eq_setEdiam hD.isStronglyConnected,
        natCast_setDiam_eq_setEdiam hD.isStronglyConnected]
      exact setEdiam_mono hsub
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp [setDiam_def] at hk

/-- Independence of `k` in `changeBaseComponent` once `k` exceeds the uniform radius of `f`. -/
theorem changeBaseComponent_eq_of_le {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) {f : FiniteSupportConfig S X s₀ → ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hf : ∀ Λ : Finset X, k₁ < setDiam D Λ → exactSupportComponent s₀ f Λ = 0) (Λ' : Finset X) :
    changeBaseComponent D s₀ s₁ f k₁ Λ' = changeBaseComponent D s₀ s₁ f k₂ Λ' := by
  classical
  by_cases hne : Λ'.Nonempty
  · let F₂ := containingBoundedFinsets hD k₂ hne
    have hF₁ : ∀ Λ, Λ' ⊆ Λ ∧ setDiam D Λ ≤ k₁ → Λ ∈ F₂ := by
      intro Λ ⟨hsub, hdiam⟩
      exact (mem_containingBoundedFinsets_iff hD k₂ hne Λ).mpr ⟨hsub, hdiam.trans hk⟩
    rw [changeBaseComponent_nonempty_eq_sum s₀ s₁ f k₁ hne F₂ hF₁,
      changeBaseComponent_nonempty_eq_sum_finset hD s₀ s₁ f k₂ hne]
    refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
    obtain ⟨hsub, _⟩ := (mem_containingBoundedFinsets_iff hD k₂ hne Λ).mp hΛ
    by_cases hdiam₁ : setDiam D Λ ≤ k₁
    · simp [hsub, hdiam₁]
    · have hgt : k₁ < setDiam D Λ := Nat.lt_of_not_le hdiam₁
      have hcomp := hf Λ hgt
      have hzero : exactSupportComponent s₁
          (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f Λ)) Λ' = 0 := by
        rw [hcomp]
        have hzero_embed : embedLocalToBase s₀ s₁ Λ (0 : FiniteSupportConfig S X s₀ → ℝ) = 0 := rfl
        rw [hzero_embed, exactSupportComponent_zero]
      simp [hsub, hdiam₁, hzero]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    ext η
    simp

theorem changeBaseComponent_add {D : Digraph X} (hD : IsConnectedLocallyFinite D) (s₀ s₁ : S)
    (f g : FiniteSupportConfig S X s₀ → ℝ) (k : ℕ) (Λ' : Finset X) :
    changeBaseComponent D s₀ s₁ (f + g) k Λ' =
      changeBaseComponent D s₀ s₁ f k Λ' + changeBaseComponent D s₀ s₁ g k Λ' := by
  by_cases hne : Λ'.Nonempty
  · simp only [changeBaseComponent_nonempty_eq_sum_finset hD _ _ _ k hne]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Λ _ ↦ ?_
    rw [exactSupportComponent_add, embedLocalToBase_add, exactSupportComponent_add]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    ext η
    simp

theorem changeBaseComponent_smul {D : Digraph X} (hD : IsConnectedLocallyFinite D) (s₀ s₁ : S)
    (c : ℝ) (f : FiniteSupportConfig S X s₀ → ℝ) (k : ℕ) (Λ' : Finset X) :
    changeBaseComponent D s₀ s₁ (c • f) k Λ' =
      c • changeBaseComponent D s₀ s₁ f k Λ' := by
  by_cases hne : Λ'.Nonempty
  · simp only [changeBaseComponent_nonempty_eq_sum_finset hD _ _ _ k hne]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun Λ _ ↦ ?_
    rw [exactSupportComponent_smul, embedLocalToBase_smul, exactSupportComponent_smul]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    ext η
    simp [smul_eq_mul]

/-- The base-state change function $u'(f) \in C_{\mathrm{unif}}(S^X_{s_1})$ from Proposition
`prop: independent`. -/
noncomputable def changeBaseFun (D : Digraph X) (s₀ s₁ : S)
    (f : FiniteSupportConfig S X s₀ → ℝ) : FiniteSupportConfig S X s₁ → ℝ := by
  classical
  exact if h : IsUniform D f then
    let k := Nat.find ((isUniform_iff_nat D f).mp h)
    exactSupportSum (changeBaseComponent D s₀ s₁ f k)
  else
    0

/-- Formula for `changeBaseFun` for any integer cutoff `k` valid for `f`. -/
theorem changeBaseFun_eq_exactSupportSum {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) {f : FiniteSupportConfig S X s₀ → ℝ} {k : ℕ} (hk : 0 < k)
    (hf : ∀ Λ : Finset X, k < setDiam D Λ → exactSupportComponent s₀ f Λ = 0) :
    changeBaseFun D s₀ s₁ f = exactSupportSum (changeBaseComponent D s₀ s₁ f k) := by
  classical
  have hunif : IsUniform D f := (isUniform_iff_nat D f).mpr ⟨k, hk, hf⟩
  simp only [changeBaseFun, dite_eq_left hunif]
  let k₀ := Nat.find ((isUniform_iff_nat D f).mp hunif)
  have hk₀_spec : 0 < k₀ ∧ ∀ Λ : Finset X, k₀ < setDiam D Λ → exactSupportComponent s₀ f Λ = 0 :=
    Nat.find_spec ((isUniform_iff_nat D f).mp hunif)
  have hk₀_le : k₀ ≤ k := Nat.find_le ⟨hk, hf⟩
  congr 1
  funext Λ'
  exact changeBaseComponent_eq_of_le hD s₀ s₁ hk₀_le hk₀_spec.2 Λ'

theorem changeBaseFun_exactSupportComponent {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) {f : FiniteSupportConfig S X s₀ → ℝ} {k : ℕ} (hk : 0 < k)
    (hf : ∀ Λ : Finset X, k < setDiam D Λ → exactSupportComponent s₀ f Λ = 0) (Λ' : Finset X) :
    exactSupportComponent s₁ (changeBaseFun D s₀ s₁ f) Λ' =
      changeBaseComponent D s₀ s₁ f k Λ' := by
  rw [changeBaseFun_eq_exactSupportSum hD s₀ s₁ hk hf]
  exact (exactSupportComponent_eq_of_sum_eq
    (changeBaseComponent_isExactSupport hD s₀ s₁ f k) rfl Λ').symm

theorem changeBaseFun_isUniform {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) (f : FiniteSupportConfig S X s₀ → ℝ) :
    IsUniform D (changeBaseFun D s₀ s₁ f) := by
  classical
  by_cases h : IsUniform D f
  · obtain ⟨k, hk, hf⟩ := (isUniform_iff_nat D f).mp h
    rw [isUniform_iff_nat]
    refine ⟨k, hk, fun Λ' hΛ' ↦ ?_⟩
    rw [changeBaseFun_exactSupportComponent hD s₀ s₁ hk hf Λ']
    exact changeBaseComponent_eq_zero_of_gt hD s₀ s₁ f k hΛ'
  · simp only [changeBaseFun, dite_eq_right h]
    exact IsUniform.zero D s₁

@[simp]
theorem changeBaseFun_apply_base {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) {f : FiniteSupportConfig S X s₀ → ℝ} (hf : IsUniform D f) :
    changeBaseFun D s₀ s₁ f (baseFiniteConfig s₁) = f (baseFiniteConfig s₀) := by
  obtain ⟨k, hk, hfk⟩ := (isUniform_iff_nat D f).mp hf
  rw [changeBaseFun_eq_exactSupportSum hD s₀ s₁ hk hfk, exactSupportSum_def]
  simp

theorem changeBaseFun_add {D : Digraph X} (hD : IsConnectedLocallyFinite D) (s₀ s₁ : S)
    {f g : FiniteSupportConfig S X s₀ → ℝ} (hf : IsUniform D f) (hg : IsUniform D g) :
    changeBaseFun D s₀ s₁ (f + g) = changeBaseFun D s₀ s₁ f + changeBaseFun D s₀ s₁ g := by
  obtain ⟨k₁, hk₁, hfk⟩ := (isUniform_iff_nat D f).mp hf
  obtain ⟨k₂, hk₂, hgk⟩ := (isUniform_iff_nat D g).mp hg
  let k := max k₁ k₂
  have hk : 0 < k := lt_of_lt_of_le hk₁ (le_max_left _ _)
  have hfk' : ∀ Λ, k < setDiam D Λ → exactSupportComponent s₀ f Λ = 0 :=
    fun Λ h ↦ hfk Λ (lt_of_le_of_lt (le_max_left _ _) h)
  have hgk' : ∀ Λ, k < setDiam D Λ → exactSupportComponent s₀ g Λ = 0 :=
    fun Λ h ↦ hgk Λ (lt_of_le_of_lt (le_max_right _ _) h)
  have hfgk : ∀ Λ, k < setDiam D Λ → exactSupportComponent s₀ (f + g) Λ = 0 := by
    intro Λ h
    rw [exactSupportComponent_add, hfk' Λ h, hgk' Λ h, add_zero]
  rw [changeBaseFun_eq_exactSupportSum hD s₀ s₁ hk hfgk,
    changeBaseFun_eq_exactSupportSum hD s₀ s₁ hk hfk',
    changeBaseFun_eq_exactSupportSum hD s₀ s₁ hk hgk']
  ext η
  simp only [exactSupportSum_def, Pi.add_apply, changeBaseComponent_add hD]
  rw [Finset.sum_add_distrib]

theorem changeBaseFun_smul {D : Digraph X} (hD : IsConnectedLocallyFinite D) (s₀ s₁ : S)
    (c : ℝ) {f : FiniteSupportConfig S X s₀ → ℝ} (hf : IsUniform D f) :
    changeBaseFun D s₀ s₁ (c • f) = c • changeBaseFun D s₀ s₁ f := by
  obtain ⟨k, hk, hfk⟩ := (isUniform_iff_nat D f).mp hf
  have hcfk : ∀ Λ, k < setDiam D Λ → exactSupportComponent s₀ (c • f) Λ = 0 := by
    intro Λ h
    rw [exactSupportComponent_smul, hfk Λ h, smul_zero]
  rw [changeBaseFun_eq_exactSupportSum hD s₀ s₁ hk hcfk,
    changeBaseFun_eq_exactSupportSum hD s₀ s₁ hk hfk]
  ext η
  simp only [exactSupportSum_def, Pi.smul_apply, smul_eq_mul, changeBaseComponent_smul hD,
    Finset.mul_sum]

/-- Key finite identity on `changeBaseComponent` for local functions: on any local function
$f \in C_{\mathrm{loc}}(S^X)$, `changeBaseFun D s₀ s₁ (f|_{S^X_{s_0}})` agrees with
$f|_{S^X_{s_1}} + (f(\star_{s_0}) - f(\star_{s_1}))$. -/
theorem changeBaseFun_apply_local {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) {f : Config S X → ℝ} (hf : IsLocal f) :
    changeBaseFun D s₀ s₁ (restrictToFiniteConfig s₀ f) =
      restrictToFiniteConfig s₁ f +
        fun _ ↦ f (baseConfig s₀) - f (baseConfig s₁) := by
  classical
  rcases hf with ⟨Λ₀, hΛ₀⟩
  let k : ℕ := setDiam D Λ₀ + 1
  have hk : 0 < k := Nat.succ_pos _
  have hfk : ∀ Λ, k < setDiam D Λ →
      exactSupportComponent s₀ (restrictToFiniteConfig s₀ f) Λ = 0 := by
    intro Λ hΛ
    have hnot : ¬ (Λ ⊆ Λ₀) := by
      intro hsub
      have hle : setDiam D Λ ≤ setDiam D Λ₀ := by
        rw [← Nat.cast_le (α := ℕ∞), natCast_setDiam_eq_setEdiam hD.isStronglyConnected,
          natCast_setDiam_eq_setEdiam hD.isStronglyConnected]
        exact setEdiam_mono hsub
      omega
    exact exactSupportComponent_eq_zero_of_isFiniteLocalOn hΛ₀.restrictToFiniteConfig hnot
  rw [changeBaseFun_eq_exactSupportSum hD s₀ s₁ hk hfk]
  let g : FiniteSupportConfig S X s₁ → ℝ :=
    restrictToFiniteConfig s₁ f + fun _ ↦ f (baseConfig s₀) - f (baseConfig s₁)
  have hcomp_eq : ∀ Λ' : Finset X,
      changeBaseComponent D s₀ s₁ (restrictToFiniteConfig s₀ f) k Λ' =
        exactSupportComponent s₁ g Λ' := by
    intro Λ'
    by_cases hne : Λ'.Nonempty
    · have hne0 : Λ' ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
      have hg_comp : exactSupportComponent s₁ g Λ' =
          exactSupportComponent s₁ (restrictToFiniteConfig s₁ f) Λ' := by
        have hc_supp : IsExactSupport s₁ ∅
            (fun _ : FiniteSupportConfig S X s₁ ↦ f (baseConfig s₀) - f (baseConfig s₁)) :=
          isExactSupport_empty_iff.mpr ⟨_, rfl⟩
        change exactSupportComponent s₁
            (restrictToFiniteConfig s₁ f +
              fun _ : FiniteSupportConfig S X s₁ ↦ f (baseConfig s₀) - f (baseConfig s₁)) Λ' =
          exactSupportComponent s₁ (restrictToFiniteConfig s₁ f) Λ'
        rw [exactSupportComponent_add, exactSupportComponent_of_isExactSupport_ne hc_supp hne0,
          add_zero]
      rw [hg_comp, changeBaseComponent_nonempty_eq_sum_finset hD s₀ s₁ _ k hne]
      let F := containingBoundedFinsets hD k hne
      have hsub_F : ∀ Λ ∈ Λ₀.powerset.filter (fun Λ ↦ Λ' ⊆ Λ), Λ ∈ F := by
        intro Λ hΛ
        simp only [Finset.mem_filter, Finset.mem_powerset] at hΛ
        refine (mem_containingBoundedFinsets_iff hD k hne Λ).mpr ⟨hΛ.2, ?_⟩
        have hle : setDiam D Λ ≤ setDiam D Λ₀ := by
          rw [← Nat.cast_le (α := ℕ∞), natCast_setDiam_eq_setEdiam hD.isStronglyConnected,
            natCast_setDiam_eq_setEdiam hD.isStronglyConnected]
          exact setEdiam_mono hΛ.1
        omega
      have hsum_F :
          ∑ Λ ∈ F, exactSupportComponent s₁
              (embedLocalToBase s₀ s₁ Λ
                (exactSupportComponent s₀ (restrictToFiniteConfig s₀ f) Λ)) Λ' =
            ∑ Λ ∈ Λ₀.powerset.filter (fun Λ ↦ Λ' ⊆ Λ),
              exactSupportComponent s₁
                (embedLocalToBase s₀ s₁ Λ
                  (exactSupportComponent s₀ (restrictToFiniteConfig s₀ f) Λ)) Λ' := by
        refine (Finset.sum_subset hsub_F ?_).symm
        intro Λ hΛ hnot
        simp only [Finset.mem_filter, Finset.mem_powerset] at hnot
        obtain ⟨hsub, _⟩ := (mem_containingBoundedFinsets_iff hD k hne Λ).mp hΛ
        have hnotΛ₀ : ¬ (Λ ⊆ Λ₀) := fun h ↦ hnot ⟨h, hsub⟩
        have hzero : exactSupportComponent s₀ (restrictToFiniteConfig s₀ f) Λ = 0 :=
          exactSupportComponent_eq_zero_of_isFiniteLocalOn hΛ₀.restrictToFiniteConfig hnotΛ₀
        rw [hzero]
        have hzero_e : embedLocalToBase s₀ s₁ Λ (0 : FiniteSupportConfig S X s₀ → ℝ) = 0 := rfl
        rw [hzero_e, exactSupportComponent_zero]
      rw [hsum_F]
      have hsum_all :
          ∑ Λ ∈ Λ₀.powerset.filter (fun Λ ↦ Λ' ⊆ Λ),
              exactSupportComponent s₁
                (embedLocalToBase s₀ s₁ Λ
                  (exactSupportComponent s₀ (restrictToFiniteConfig s₀ f) Λ)) Λ' =
            ∑ Λ ∈ Λ₀.powerset,
              exactSupportComponent s₁
                (embedLocalToBase s₀ s₁ Λ
                  (exactSupportComponent s₀ (restrictToFiniteConfig s₀ f) Λ)) Λ' := by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro Λ hΛ hnot
        simp only [Finset.mem_filter, hΛ, true_and] at hnot
        exact exactSupportComponent_eq_zero_of_isFiniteLocalOn
          (embedLocalToBase_isFiniteLocalOn s₀ s₁ Λ _) hnot
      rw [hsum_all]
      have hlin' :
          ∑ Λ ∈ Λ₀.powerset,
            exactSupportComponent s₁
              (embedLocalToBase s₀ s₁ Λ
                (exactSupportComponent s₀ (restrictToFiniteConfig s₀ f) Λ)) Λ' =
          exactSupportComponent s₁
            (∑ Λ ∈ Λ₀.powerset,
              embedLocalToBase s₀ s₁ Λ
                (exactSupportComponent s₀ (restrictToFiniteConfig s₀ f) Λ)) Λ' := by
        change ∑ Λ ∈ Λ₀.powerset,
            exactSupportComponentLinear s₁ Λ'
              (embedLocalToBase s₀ s₁ Λ
                (exactSupportComponent s₀ (restrictToFiniteConfig s₀ f) Λ)) =
          exactSupportComponentLinear s₁ Λ'
            (∑ Λ ∈ Λ₀.powerset,
              embedLocalToBase s₀ s₁ Λ
                (exactSupportComponent s₀ (restrictToFiniteConfig s₀ f) Λ))
        rw [map_sum]
      rw [hlin']
      have hcollapse :
          ∑ Λ ∈ Λ₀.powerset,
            embedLocalToBase s₀ s₁ Λ
              (exactSupportComponent s₀ (restrictToFiniteConfig s₀ f) Λ) =
          embedLocalToBase s₀ s₁ Λ₀ (restrictToFiniteConfig s₀ f) := by
        have hstep : ∀ Λ ∈ Λ₀.powerset,
            embedLocalToBase s₀ s₁ Λ
              (exactSupportComponent s₀ (restrictToFiniteConfig s₀ f) Λ) =
            embedLocalToBase s₀ s₁ Λ₀
              (exactSupportComponent s₀ (restrictToFiniteConfig s₀ f) Λ) := by
          intro Λ hΛ
          ext η
          simp only [embedLocalToBase_def]
          apply (exactSupportComponent_isExactSupport s₀ _ Λ).1
          intro x hx
          have hxΛ : x ∈ (Λ : Set X) := hx
          have hxΛ₀ : x ∈ (Λ₀ : Set X) := Finset.mem_powerset.mp hΛ hx
          simp [hxΛ, hxΛ₀]
        rw [Finset.sum_congr rfl hstep]
        ext η
        simp only [Finset.sum_apply, embedLocalToBase_def]
        have hsum_op := congrFun (sum_exactSupportComponent_eq_restrictOp s₀
          (restrictToFiniteConfig s₀ f) Λ₀) (restrictFinsetToFinite s₀ Λ₀ η.1)
        rw [restrictOp_eq_self_of_isFiniteLocalOn hΛ₀.restrictToFiniteConfig] at hsum_op
        simpa [Finset.sum_apply] using hsum_op
      rw [hcollapse, embedLocalToBase_eq_restrictToFiniteConfig hΛ₀]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      ext η
      simp [g]
  rw [show exactSupportSum (changeBaseComponent D s₀ s₁ (restrictToFiniteConfig s₀ f) k) =
      exactSupportSum (exactSupportComponent s₁ g) from by
    congr 1; funext Λ'; exact hcomp_eq Λ']
  exact exactSupportSum_component s₁ g

end BaseStateTransfer

end Papers.arxiv_2408_12886
