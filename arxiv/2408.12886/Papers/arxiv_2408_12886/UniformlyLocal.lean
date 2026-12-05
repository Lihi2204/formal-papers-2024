module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "On Uniform Functions on Configuration Spaces of Large Scale
Interacting Systems", arXiv:2408.12886, https://arxiv.org/abs/2408.12886,
DOI: 10.30757/ALEA.v23-25. Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_12886.BaseEquiv

/-!
# Uniformly Local Systems and Uniform Functions

Establishes the bijective correspondence between uniform functions in $C^0_{\mathrm{unif}}(S^X)$
and sums $\sum_{x \in X} f_x$ of uniformly local systems $(f_x)_{x \in X}$ over a connected
locally finite symmetric digraph $(X, E)$.

## Main declarations

- `Papers.arxiv_2408_12886.IsUniformlyLocalWithRadius`,
  `Papers.arxiv_2408_12886.IsUniformlyLocalSystem`: systems $(f_x)_{x \in X}$ of observables
  local at $x$ with a uniform radius $R > 0$.
- `Papers.arxiv_2408_12886.normalizeAtBase`, `Papers.arxiv_2408_12886.uniformlyLocalSum`,
  `Papers.arxiv_2408_12886.uniformlyLocalSum_isUniform`,
  `Papers.arxiv_2408_12886.uniformlyLocalSumModConst`: well-definedness and uniformity of
  $\sum_{x \in X} f_x$ (Proposition `prop: sum`).
- `Papers.arxiv_2408_12886.changeBaseModConst_uniformlyLocalSum`: compatibility of
  `uniformlyLocalSum` with base-state changes.
- `Papers.arxiv_2408_12886.uniformlyLocalDecomposition`,
  `Papers.arxiv_2408_12886.exists_uniformlyLocalSystem_sum`: explicit decomposition
  $f = \sum_{x \in X} f_x$ of every uniform function (Proposition `prop: converse`).

## Source correspondence

All references are to `_UniformFunctions_v1.6.tex`
(`arXiv:2408.12886`, Section 2):
- `\label{prop: sum}` (and `\label{prop: one}`): `IsUniformlyLocalWithRadius`,
  `IsUniformlyLocalSystem`, `uniformlyLocalSum`, `uniformlyLocalSum_isUniform`,
  `uniformlyLocalSumModConst`, `changeBaseModConst_uniformlyLocalSum`.
- `\label{prop: converse}`: `uniformlyLocalDecomposition`, `uniformlyLocalSum_decomposition`,
  `exists_uniformlyLocalSystem_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_12886

open Finset Function Set

section UniformlyLocalSystems

variable {S X : Type*}

/-- A family $(f_x)_{x \in X}$ of functions on $S^X$ is uniformly local with radius $R > 0$ if
every $f_x$ is local at $x$ with radius $R$. -/
def IsUniformlyLocalWithRadius (D : Digraph X) (R : ℝ) (f : X → Config S X → ℝ) : Prop :=
  0 < R ∧ ∀ x : X, IsLocalOn (ball D x R) (f x)

/-- Definitional unfolding of `IsUniformlyLocalWithRadius`. -/
lemma isUniformlyLocalWithRadius_def (D : Digraph X) (R : ℝ) (f : X → Config S X → ℝ) :
    IsUniformlyLocalWithRadius D R f = (0 < R ∧ ∀ x : X, IsLocalOn (ball D x R) (f x)) := rfl

/-- A family $(f_x)_{x \in X}$ in $C^0(S^X)$ (represented via $C(S^X)$) is uniformly local if
there exists $R > 0$ such that every $f_x$ is local at $x$ with radius $R$. -/
def IsUniformlyLocalSystem (D : Digraph X) (f : X → Config S X → ℝ) : Prop :=
  ∃ R : ℝ, IsUniformlyLocalWithRadius D R f

/-- Definitional unfolding of `IsUniformlyLocalSystem`. -/
lemma isUniformlyLocalSystem_def (D : Digraph X) (f : X → Config S X → ℝ) :
    IsUniformlyLocalSystem D f = ∃ R : ℝ, IsUniformlyLocalWithRadius D R f := rfl

/-- Adding a constant preserves `IsLocalOn`. -/
theorem isLocalOn_add_const_iff {Λ : Set X} {f : Config S X → ℝ} (c : ℝ) :
    IsLocalOn Λ (fun η ↦ f η + c) ↔ IsLocalOn Λ f := by
  constructor
  · intro h η η' hagree
    have := h η η' hagree
    linarith
  · intro h η η' hagree
    simp [h η η' hagree]

/-- The normalized representative of $f_x$ at base state $s_0$:
$(f_x - f_x(\star_{s_0}))|_{S^X_{s_0}}$. -/
def normalizeAtBase (s₀ : S) (f : Config S X → ℝ) : FiniteSupportConfig S X s₀ → ℝ :=
  fun η ↦ f η.1 - f (baseConfig s₀)

/-- Definitional unfolding of `normalizeAtBase`. -/
lemma normalizeAtBase_def (s₀ : S) (f : Config S X → ℝ) (η : FiniteSupportConfig S X s₀) :
    normalizeAtBase s₀ f η = f η.1 - f (baseConfig s₀) := rfl

@[simp]
theorem normalizeAtBase_base (s₀ : S) (f : Config S X → ℝ) :
    normalizeAtBase s₀ f (baseFiniteConfig s₀) = 0 := by
  simp [normalizeAtBase]

theorem normalizeAtBase_isFiniteLocalOn {s₀ : S} {Λ : Set X} {f : Config S X → ℝ}
    (hf : IsLocalOn Λ f) : IsFiniteLocalOn Λ (normalizeAtBase s₀ f) := by
  intro η η' h
  simp only [normalizeAtBase, hf η.1 η'.1 h]

/-- The sum $f = \sum_{x \in X} (f_x - f_x(\star_{s_0}))$ of a uniformly local system on
$S^X_{s_0}$. -/
noncomputable def uniformlyLocalSum (s₀ : S) (f : X → Config S X → ℝ)
    (η : FiniteSupportConfig S X s₀) : ℝ :=
  ∑' x : X, normalizeAtBase s₀ (f x) η

/-- Definitional unfolding of `uniformlyLocalSum`. -/
lemma uniformlyLocalSum_def (s₀ : S) (f : X → Config S X → ℝ)
    (η : FiniteSupportConfig S X s₀) :
    uniformlyLocalSum s₀ f η = ∑' x : X, normalizeAtBase s₀ (f x) η := rfl

/-- If $B(x, R) \cap \mathrm{Supp}(\eta) = \emptyset$, then the normalized value $(f_x(\eta) -
f_x(\star))$ vanishes. -/
theorem normalizeAtBase_eq_zero_of_disjoint {D : Digraph X} {s₀ : S} {x : X} {R : ℝ}
    {f : Config S X → ℝ} (hf : IsLocalOn (ball D x R) f) {η : FiniteSupportConfig S X s₀}
    (hdisj : Disjoint (ball D x R) (η.supp : Set X)) :
    normalizeAtBase s₀ f η = 0 := by
  have heq : f η.1 = f (baseConfig s₀) := by
    apply hf
    intro z hz
    by_contra hne
    have hzsupp : z ∈ (η.supp : Set X) := by
      simpa [FiniteSupportConfig.mem_supp_iff] using hne
    exact Set.disjoint_left.mp hdisj hz hzsupp
  simp [normalizeAtBase, heq]

/-- For a uniformly local system $(f_x)_{x \in X}$ on a connected locally finite symmetric digraph,
the sum $\sum_{x \in X} (f_x(\eta) - f_x(\star))$ has finite support at every $\eta \in S^X_*$. -/
theorem uniformlyLocalSum_eq_sum {D : Digraph X} (_hD : IsConnectedLocallyFinite D)
    {s₀ : S} {R : ℝ} {f : X → Config S X → ℝ} (hf : IsUniformlyLocalWithRadius D R f)
    (η : FiniteSupportConfig S X s₀) (F : Finset X)
    (hF : ∀ x : X, (ball D x R ∩ (η.supp : Set X)).Nonempty → x ∈ F) :
    uniformlyLocalSum s₀ f η = ∑ x ∈ F, normalizeAtBase s₀ (f x) η := by
  rw [uniformlyLocalSum_def]
  refine tsum_eq_sum fun x hx ↦ ?_
  apply normalizeAtBase_eq_zero_of_disjoint (hf.2 x)
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  exact hx (hF x (Set.nonempty_iff_ne_empty.mpr hne))

/-- Proposition `prop: sum`: If $(f_x)_{x \in X}$ is a uniformly local system on a connected
locally finite symmetric digraph $(X, E)$, then $f = \sum_{x \in X} f_x$ defines a uniform
function in $C_{\mathrm{unif}}(S^X_{s_0})$ (with cutoff radius $2R$). -/
theorem uniformlyLocalSum_isUniform {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) {R : ℝ} {f : X → Config S X → ℝ} (hf : IsUniformlyLocalWithRadius D R f) :
    IsUniform D (uniformlyLocalSum s₀ f) := by
  classical
  refine ⟨2 * R, by linarith [hf.1], fun Λ hΛ ↦ ?_⟩
  have hnot_sub : ∀ x : X, ¬ ((Λ : Set X) ⊆ ball D x R) := by
    intro x hsub
    have hle : (setDiam D Λ : ℝ) ≤ 2 * R := by
      rw [setDiam_le_real_iff hD.isStronglyConnected (by linarith [hf.1])]
      intro u hu v hv
      have hu' : (D.dist x u : ℝ) < R := (mem_ball_iff_dist hD.isStronglyConnected).mp (hsub hu)
      have hv' : (D.dist x v : ℝ) < R := (mem_ball_iff_dist hD.isStronglyConnected).mp (hsub hv)
      have htri : D.dist u v ≤ D.dist u x + D.dist x v :=
        hD.isStronglyConnected.dist_triangle u x v
      rw [dist_symm_of_isSymmetric hD.isSymmetric u x] at htri
      have htri' : (D.dist u v : ℝ) ≤ (D.dist x u : ℝ) + (D.dist x v : ℝ) := by exact_mod_cast htri
      linarith
    linarith
  let F : Finset X := (finite_centers_ball_inter_nonempty hD Λ R).toFinset
  have hF_cover : ∀ η : FiniteSupportConfig S X s₀, η.supp ⊆ Λ →
      uniformlyLocalSum s₀ f η = ∑ x ∈ F, normalizeAtBase s₀ (f x) η := by
    intro η hη
    refine uniformlyLocalSum_eq_sum hD hf η F fun x ⟨y, hyb, hys⟩ ↦ ?_
    rw [Set.Finite.mem_toFinset]
    exact ⟨y, hyb, hη hys⟩
  let G : FiniteSupportConfig S X s₀ → ℝ := ∑ x ∈ F, normalizeAtBase s₀ (f x)
  have hres_eq : restrictOp s₀ (Λ : Set X) (uniformlyLocalSum s₀ f) =
      restrictOp s₀ (Λ : Set X) G := by
    ext η
    simp only [restrictOp_apply]
    have hsupp : (restrictFiniteConfig s₀ (Λ : Set X) η).supp ⊆ Λ := by
      intro z hz
      rw [FiniteSupportConfig.mem_supp_iff, restrictFiniteConfig_coe] at hz
      by_contra hnot
      have hnot' : z ∉ (Λ : Set X) := hnot
      exact hz (restrictConfig_of_notMem hnot')
    rw [hF_cover _ hsupp]
    simp [G]
  have hcomp_eq : exactSupportComponent s₀ (uniformlyLocalSum s₀ f) Λ =
      exactSupportComponent s₀ G Λ := by
    simp only [exactSupportComponent_def]
    refine Finset.sum_congr rfl fun Λ' hΛ' ↦ ?_
    congr 1
    have hsub' : (Λ' : Set X) ⊆ (Λ : Set X) := Finset.mem_powerset.mp hΛ'
    have h1 := congrArg (restrictOp s₀ (Λ' : Set X)) hres_eq
    rw [restrictOp_comp, restrictOp_comp, Set.inter_eq_self_of_subset_right hsub'] at h1
    exact h1
  rw [hcomp_eq]
  change exactSupportComponentLinear s₀ Λ (∑ x ∈ F, normalizeAtBase s₀ (f x)) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hbx : (ball D x R).Finite := ball_finite hD.isLocallyFinite x R
  have hnot_fin : ¬ (Λ ⊆ hbx.toFinset) := by
    intro h
    apply hnot_sub x
    intro y hy
    simpa using h hy
  have hloc_x : IsFiniteLocalOn (hbx.toFinset : Set X) (normalizeAtBase s₀ (f x)) := by
    simpa [Set.Finite.coe_toFinset] using normalizeAtBase_isFiniteLocalOn (hf.2 x)
  exact exactSupportComponent_eq_zero_of_isFiniteLocalOn hloc_x hnot_fin

/-- The uniform function in $C^0_{\mathrm{unif}}(S^X_{s_0})$ associated to a uniformly local
system $(f_x)_{x \in X}$ (Proposition `prop: sum`). -/
noncomputable def uniformlyLocalSumModConst {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) {R : ℝ} {f : X → Config S X → ℝ} (hf : IsUniformlyLocalWithRadius D R f) :
    UniformFunctionsModConst S X D s₀ :=
  Submodule.Quotient.mk ⟨uniformlyLocalSum s₀ f, uniformlyLocalSum_isUniform hD s₀ hf⟩

/-- Definitional unfolding of `uniformlyLocalSumModConst`. -/
lemma uniformlyLocalSumModConst_def {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) {R : ℝ} {f : X → Config S X → ℝ} (hf : IsUniformlyLocalWithRadius D R f) :
    uniformlyLocalSumModConst hD s₀ hf =
      Submodule.Quotient.mk ⟨uniformlyLocalSum s₀ f, uniformlyLocalSum_isUniform hD s₀ hf⟩ := rfl

/-- Independence of base state in Proposition `prop: sum`: `changeBase` sends
`uniformlyLocalSum s₀ f` to `uniformlyLocalSum s₁ f` modulo constants. -/
theorem changeBaseModConst_uniformlyLocalSum {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) {R : ℝ} {f : X → Config S X → ℝ} (hf : IsUniformlyLocalWithRadius D R f) :
    changeBaseModConst hD s₀ s₁ (uniformlyLocalSumModConst hD s₀ hf) =
      uniformlyLocalSumModConst hD s₁ hf := by
  classical
  let g₀ : FiniteSupportConfig S X s₀ → ℝ := uniformlyLocalSum s₀ f
  let g₁ : FiniteSupportConfig S X s₁ → ℝ := uniformlyLocalSum s₁ f
  have hg₀ : IsUniform D g₀ := uniformlyLocalSum_isUniform hD s₀ hf
  have hg₁ : IsUniform D g₁ := uniformlyLocalSum_isUniform hD s₁ hf
  have hnorm₀ : g₀ (baseFiniteConfig s₀) = 0 := by
    simp only [g₀, uniformlyLocalSum_def]
    simp [normalizeAtBase]
  have hnorm₁ : g₁ (baseFiniteConfig s₁) = 0 := by
    simp only [g₁, uniformlyLocalSum_def]
    simp [normalizeAtBase]
  suffices hfun : changeBaseFun D s₀ s₁ g₀ = g₁ by
    simp only [uniformlyLocalSumModConst, changeBaseModConst_mk]
    congr 1
    exact Subtype.ext hfun
  obtain ⟨k₁, hk₁, hfk₁⟩ := (isUniform_iff_nat D g₀).mp hg₀
  obtain ⟨k₂, hk₂, hfk₂⟩ := (isUniform_iff_nat D g₁).mp hg₁
  let kR : ℕ := Nat.ceil (2 * R) + 1
  let k : ℕ := max k₁ (max k₂ kR)
  have hk : 0 < k := lt_of_lt_of_le hk₁ (le_max_left _ _)
  have hk_g₀ : ∀ Λ, k < setDiam D Λ → exactSupportComponent s₀ g₀ Λ = 0 :=
    fun Λ h ↦ hfk₁ Λ (lt_of_le_of_lt (le_max_left _ _) h)
  have hk_g₁ : ∀ Λ, k < setDiam D Λ → exactSupportComponent s₁ g₁ Λ = 0 :=
    fun Λ h ↦ hfk₂ Λ (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) h)
  have hkR_le : (2 * R) < (k : ℝ) := by
    have h1 : 2 * R ≤ (Nat.ceil (2 * R) : ℝ) := Nat.le_ceil (2 * R)
    have h2 : (Nat.ceil (2 * R) : ℝ) < (kR : ℝ) := by norm_cast; omega
    have h3 : kR ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
    have h4 : (kR : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr h3
    linarith
  rw [changeBaseFun_eq_exactSupportSum hD s₀ s₁ hk hk_g₀, ← exactSupportSum_component s₁ g₁]
  congr 1
  funext Λ'
  by_cases hne : Λ'.Nonempty
  · by_cases hdiam_lt : k < setDiam D Λ'
    · rw [changeBaseComponent_eq_zero_of_gt hD s₀ s₁ g₀ k hdiam_lt, hk_g₁ Λ' hdiam_lt]
    · have hdiam_le : setDiam D Λ' ≤ k := Nat.le_of_not_lt hdiam_lt
      rw [changeBaseComponent_nonempty_eq_sum_finset hD s₀ s₁ g₀ k hne]
      let F := containingBoundedFinsets hD k hne
      have hC_fin : (⋃ Λ ∈ F, {x : X | (ball D x R ∩ (Λ : Set X)).Nonempty}).Finite :=
        F.finite_toSet.biUnion fun Λ _ ↦ finite_centers_ball_inter_nonempty hD Λ R
      let C : Finset X := hC_fin.toFinset
      have hrestrict_eq : ∀ (s : S) (Λ : Finset X),
          (∀ x, (ball D x R ∩ (Λ : Set X)).Nonempty → x ∈ C) →
          restrictOp s (Λ : Set X) (uniformlyLocalSum s f) =
            restrictOp s (Λ : Set X) (∑ x ∈ C, normalizeAtBase s (f x)) := by
        intro s Λ hΛC
        ext η
        simp only [restrictOp_apply, Finset.sum_apply]
        have hsupp : (restrictFiniteConfig s (Λ : Set X) η).supp ⊆ Λ := by
          intro z hz
          rw [FiniteSupportConfig.mem_supp_iff, restrictFiniteConfig_coe] at hz
          by_contra hnot
          have hnot' : z ∉ (Λ : Set X) := hnot
          exact hz (restrictConfig_of_notMem hnot')
        exact uniformlyLocalSum_eq_sum hD hf _ C fun x ⟨y, hyb, hys⟩ ↦
          hΛC x ⟨y, hyb, hsupp hys⟩
      have hcomp_s : ∀ (s : S) (A : Finset X),
          (∀ x, (ball D x R ∩ (A : Set X)).Nonempty → x ∈ C) →
          exactSupportComponent s (uniformlyLocalSum s f) A =
            ∑ x ∈ C, exactSupportComponent s (normalizeAtBase s (f x)) A := by
        intro s A hAC
        have h1 : exactSupportComponent s (uniformlyLocalSum s f) A =
            exactSupportComponent s (∑ x ∈ C, normalizeAtBase s (f x)) A := by
          simp only [exactSupportComponent_def]
          refine Finset.sum_congr rfl fun A' hA' ↦ ?_
          congr 1
          have hsub' : A' ⊆ A := Finset.mem_powerset.mp hA'
          exact hrestrict_eq s A' fun x ⟨y, hyb, hyA'⟩ ↦ hAC x ⟨y, hyb, hsub' hyA'⟩
        rw [h1]
        change exactSupportComponentLinear s A (∑ x ∈ C, normalizeAtBase s (f x)) = _
        rw [map_sum]
        rfl
      have hΛ'_mem : Λ' ∈ F :=
        (mem_containingBoundedFinsets_iff hD k hne Λ').mpr ⟨Finset.Subset.rfl, hdiam_le⟩
      have hC_mem : ∀ Λ ∈ F, ∀ x, (ball D x R ∩ (Λ : Set X)).Nonempty → x ∈ C := by
        intro Λ hΛ x hx
        rw [Set.Finite.mem_toFinset, Set.mem_iUnion₂]
        exact ⟨Λ, hΛ, hx⟩
      have hF_g₀ : ∀ Λ ∈ F,
          exactSupportComponent s₀ g₀ Λ =
            ∑ x ∈ C, exactSupportComponent s₀ (normalizeAtBase s₀ (f x)) Λ :=
        fun Λ hΛ ↦ hcomp_s s₀ Λ (hC_mem Λ hΛ)
      have hΛ'_g₁ :
          exactSupportComponent s₁ g₁ Λ' =
            ∑ x ∈ C, exactSupportComponent s₁ (normalizeAtBase s₁ (f x)) Λ' :=
        hcomp_s s₁ Λ' (hC_mem Λ' hΛ'_mem)
      have hswap_C :
          ∑ Λ ∈ F, exactSupportComponent s₁
              (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ g₀ Λ)) Λ' =
            ∑ x ∈ C, ∑ Λ ∈ F, exactSupportComponent s₁
              (embedLocalToBase s₀ s₁ Λ
                (exactSupportComponent s₀ (normalizeAtBase s₀ (f x)) Λ)) Λ' := by
        have hterm : ∀ Λ ∈ F,
            exactSupportComponent s₁
              (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ g₀ Λ)) Λ' =
            ∑ x ∈ C, exactSupportComponent s₁
              (embedLocalToBase s₀ s₁ Λ
                (exactSupportComponent s₀ (normalizeAtBase s₀ (f x)) Λ)) Λ' := by
          intro Λ hΛ
          rw [hF_g₀ Λ hΛ]
          have hemb : embedLocalToBase s₀ s₁ Λ
              (∑ x ∈ C, exactSupportComponent s₀ (normalizeAtBase s₀ (f x)) Λ) =
              ∑ x ∈ C, embedLocalToBase s₀ s₁ Λ
                (exactSupportComponent s₀ (normalizeAtBase s₀ (f x)) Λ) := by
            ext η
            simp [embedLocalToBase_def, Finset.sum_apply]
          rw [hemb]
          change exactSupportComponentLinear s₁ Λ' _ = _
          rw [map_sum]
          rfl
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      rw [hswap_C, hΛ'_g₁]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      let fx : Config S X → ℝ := fun η ↦ f x η - f x (baseConfig s₀)
      have hfx_loc : IsLocal fx := by
        have hfin := ball_finite hD.isLocallyFinite x R
        refine ⟨hfin.toFinset, fun η η' h ↦ ?_⟩
        have heq := hf.2 x η η' fun y hy ↦ h y (by simpa using hy)
        simp [fx, heq]
      have hfx_cut : ∀ Λ : Finset X, k < setDiam D Λ →
          exactSupportComponent s₀ (restrictToFiniteConfig s₀ fx) Λ = 0 := by
        intro Λ hΛ
        have hfin := ball_finite hD.isLocallyFinite x R
        have hnot : ¬ (Λ ⊆ hfin.toFinset) := by
          intro hsub
          have hle : (setDiam D Λ : ℝ) ≤ 2 * R := by
            rw [setDiam_le_real_iff hD.isStronglyConnected (by linarith [hf.1])]
            intro u hu v hv
            have hu' : (D.dist x u : ℝ) < R := by
              rw [← mem_ball_iff_dist hD.isStronglyConnected]
              have := hsub hu
              simpa using this
            have hv' : (D.dist x v : ℝ) < R := by
              rw [← mem_ball_iff_dist hD.isStronglyConnected]
              have := hsub hv
              simpa using this
            have htri : D.dist u v ≤ D.dist u x + D.dist x v :=
              hD.isStronglyConnected.dist_triangle u x v
            rw [dist_symm_of_isSymmetric hD.isSymmetric u x] at htri
            have htri' : (D.dist u v : ℝ) ≤ (D.dist x u : ℝ) + (D.dist x v : ℝ) := by
              exact_mod_cast htri
            linarith
          have hk_lt : (k : ℝ) < (setDiam D Λ : ℝ) := Nat.cast_lt.mpr hΛ
          linarith
        have hfx_on : IsFiniteLocalOn (hfin.toFinset : Set X) (restrictToFiniteConfig s₀ fx) := by
          intro η η' h
          simp only [restrictToFiniteConfig_apply, fx]
          have := hf.2 x η.1 η'.1 fun y hy ↦ h y (by simpa using hy)
          simp [this]
        exact exactSupportComponent_eq_zero_of_isFiniteLocalOn hfx_on hnot
      have hcb_eq := changeBaseFun_exactSupportComponent hD s₀ s₁ hk hfx_cut Λ'
      rw [changeBaseFun_apply_local hD s₀ s₁ hfx_loc] at hcb_eq
      have hne0 : Λ' ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
      have hcsupp : IsExactSupport s₁ ∅
          (fun _ : FiniteSupportConfig S X s₁ ↦ fx (baseConfig s₀) - fx (baseConfig s₁)) :=
        isExactSupport_empty_iff.mpr ⟨_, rfl⟩
      rw [exactSupportComponent_add, exactSupportComponent_of_isExactSupport_ne hcsupp hne0,
        add_zero] at hcb_eq
      have hcsupp2 : IsExactSupport s₁ ∅
          (fun _ : FiniteSupportConfig S X s₁ ↦ f x (baseConfig s₀) - f x (baseConfig s₁)) :=
        isExactSupport_empty_iff.mpr ⟨_, rfl⟩
      have hnorm_s1 : exactSupportComponent s₁ (normalizeAtBase s₁ (f x)) Λ' =
          exactSupportComponent s₁ (restrictToFiniteConfig s₁ fx) Λ' := by
        have hdecomp : normalizeAtBase s₁ (f x) =
            restrictToFiniteConfig s₁ fx +
              fun _ ↦ f x (baseConfig s₀) - f x (baseConfig s₁) := by
          ext η
          simp [normalizeAtBase, fx]
        rw [hdecomp, exactSupportComponent_add,
          exactSupportComponent_of_isExactSupport_ne hcsupp2 hne0, add_zero]
      rw [hnorm_s1, hcb_eq, changeBaseComponent_nonempty_eq_sum_finset hD s₀ s₁ _ k hne]
      exact Finset.sum_congr rfl fun Λ _ ↦ rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    ext η
    simp [hnorm₀, hnorm₁]

/-- Proposition `prop: converse`: Every uniform function $f \in C_{\mathrm{unif}}(S^X_{s_0})$ with
$f(\star_{s_0}) = 0$ is equal on $S^X_{s_0}$ to the sum of an explicit uniformly local system
$(f_x)_{x \in X}$ defined by $f_x = \sum_{\Lambda \ni x} |\Lambda|^{-1} f^*_\Lambda$. -/
noncomputable def uniformlyLocalDecomposition {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) (f : FiniteSupportConfig S X s₀ → ℝ) (k : ℕ) (x : X) : Config S X → ℝ :=
  ∑ Λ ∈ containingBoundedFinsets hD k (Finset.singleton_nonempty x),
    ((Λ.card : ℝ)⁻¹) • extendLocalToConfig Λ (exactSupportComponent s₀ f Λ)

/-- Definitional unfolding of `uniformlyLocalDecomposition`. -/
lemma uniformlyLocalDecomposition_def {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) (f : FiniteSupportConfig S X s₀ → ℝ) (k : ℕ) (x : X) :
    uniformlyLocalDecomposition hD s₀ f k x =
      ∑ Λ ∈ containingBoundedFinsets hD k (Finset.singleton_nonempty x),
        ((Λ.card : ℝ)⁻¹) • extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) := rfl

theorem uniformlyLocalDecomposition_isLocalWithRadius {D : Digraph X}
    (hD : IsConnectedLocallyFinite D) (s₀ : S) (f : FiniteSupportConfig S X s₀ → ℝ) (k : ℕ) :
    IsUniformlyLocalWithRadius D ((k : ℝ) + 1) (uniformlyLocalDecomposition hD s₀ f k) := by
  refine ⟨by positivity, fun x ↦ ?_⟩
  refine IsLocalOn.finset_sum _ fun Λ hΛ ↦ ?_
  refine (extendLocalToConfig_isLocalOn Λ _).mono ?_ |>.smul _
  intro y hy
  rw [mem_ball_iff_dist hD.isStronglyConnected]
  have hmem := (mem_containingBoundedFinsets_iff hD k (Finset.singleton_nonempty x) Λ).mp hΛ
  have hxΛ : x ∈ Λ := hmem.1 (Finset.mem_singleton_self x)
  have hle : D.dist x y ≤ setDiam D Λ :=
    (setDiam_le_iff hD.isStronglyConnected).mp le_rfl x hxΛ y hy
  have hle' : (D.dist x y : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (hle.trans hmem.2)
  linarith

theorem uniformlyLocalDecomposition_apply_base {D : Digraph X}
    (hD : IsConnectedLocallyFinite D) (s₀ : S) (f : FiniteSupportConfig S X s₀ → ℝ) (k : ℕ)
    (x : X) : uniformlyLocalDecomposition hD s₀ f k x (baseConfig s₀) = 0 := by
  classical
  simp only [uniformlyLocalDecomposition, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    extendLocalToConfig_def]
  refine Finset.sum_eq_zero fun Λ hΛ ↦ ?_
  have hxΛ : x ∈ Λ :=
    ((mem_containingBoundedFinsets_iff hD k (Finset.singleton_nonempty x) Λ).mp hΛ).1
      (Finset.mem_singleton_self x)
  have hzero : exactSupportComponent s₀ f Λ (restrictFinsetToFinite s₀ Λ (baseConfig s₀)) = 0 := by
    refine (isExactSupport_iff_vanish_on_base.mp
      (exactSupportComponent_isExactSupport s₀ f Λ)).2 _ ⟨x, hxΛ, ?_⟩
    by_cases hx : x ∈ (Λ : Set X) <;> simp [hx]
  simp [hzero]

theorem uniformlyLocalSum_decomposition {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) {f : FiniteSupportConfig S X s₀ → ℝ} {k : ℕ} (hnorm : f (baseFiniteConfig s₀) = 0)
    (hf : ∀ Λ : Finset X, k < setDiam D Λ → exactSupportComponent s₀ f Λ = 0) :
    uniformlyLocalSum s₀ (uniformlyLocalDecomposition hD s₀ f k) = f := by
  classical
  ext η
  have hzero_outside : ∀ x ∉ η.supp,
      normalizeAtBase s₀ (uniformlyLocalDecomposition hD s₀ f k x) η = 0 := by
    intro x hx
    rw [normalizeAtBase, uniformlyLocalDecomposition_apply_base, sub_zero]
    simp only [uniformlyLocalDecomposition, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      extendLocalToConfig_def]
    refine Finset.sum_eq_zero fun Λ hΛ ↦ ?_
    have hxΛ : x ∈ Λ :=
      ((mem_containingBoundedFinsets_iff hD k (Finset.singleton_nonempty x) Λ).mp hΛ).1
        (Finset.mem_singleton_self x)
    have hnot : ¬ (Λ ⊆ η.supp) := fun h ↦ hx (h hxΛ)
    have hcomp := (exactSupportComponent_isExactSupport s₀ f Λ).apply_eq_zero_of_not_subset
      (η := restrictFinsetToFinite s₀ Λ η.1) ?_
    · simp [hcomp]
    · intro hsub
      apply hnot
      intro y hy
      have hy1 : y ∈ (restrictFinsetToFinite s₀ Λ η.1).supp := hsub hy
      rw [FiniteSupportConfig.mem_supp_iff, restrictFinsetToFinite_coe] at hy1
      rw [FiniteSupportConfig.mem_supp_iff]
      have hy2 : y ∈ (Λ : Set X) := hy
      simpa [hy2] using hy1
  rw [uniformlyLocalSum_def, tsum_eq_sum (s := η.supp) hzero_outside]
  have hnorm_eq : ∀ x ∈ η.supp,
      normalizeAtBase s₀ (uniformlyLocalDecomposition hD s₀ f k x) η =
        ∑ Λ ∈ η.supp.powerset.filter (fun Λ ↦ x ∈ Λ),
          ((Λ.card : ℝ)⁻¹) * exactSupportComponent s₀ f Λ η := by
    intro x _
    rw [normalizeAtBase, uniformlyLocalDecomposition_apply_base, sub_zero]
    simp only [uniformlyLocalDecomposition, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      extendLocalToConfig_def]
    let Cx := containingBoundedFinsets hD k (Finset.singleton_nonempty x)
    let Px := η.supp.powerset.filter (fun Λ ↦ x ∈ Λ)
    have hrewrite : ∀ Λ : Finset X,
        (Λ.card : ℝ)⁻¹ *
            exactSupportComponent s₀ f Λ (restrictFinsetToFinite s₀ Λ η.1) =
          (Λ.card : ℝ)⁻¹ * exactSupportComponent s₀ f Λ η := by
      intro Λ
      congr 1
      apply (exactSupportComponent_isExactSupport s₀ f Λ).1
      intro y hy
      have hy' : y ∈ (Λ : Set X) := hy
      simp [hy']
    simp_rw [hrewrite]
    have h1 : ∑ Λ ∈ Cx, (Λ.card : ℝ)⁻¹ * exactSupportComponent s₀ f Λ η =
        ∑ Λ ∈ Cx ∩ Px, (Λ.card : ℝ)⁻¹ * exactSupportComponent s₀ f Λ η := by
      refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
      intro Λ hΛ hnot
      have hΛnotPx : Λ ∉ Px := fun hp ↦ hnot (Finset.mem_inter.mpr ⟨hΛ, hp⟩)
      have hxΛ : x ∈ Λ :=
        ((mem_containingBoundedFinsets_iff hD k (Finset.singleton_nonempty x) Λ).mp hΛ).1
          (Finset.mem_singleton_self x)
      have hnot_sub : ¬ (Λ ⊆ η.supp) := fun hsub ↦
        hΛnotPx (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hxΛ⟩)
      rw [(exactSupportComponent_isExactSupport s₀ f Λ).apply_eq_zero_of_not_subset hnot_sub,
        mul_zero]
    have h2 : ∑ Λ ∈ Px, (Λ.card : ℝ)⁻¹ * exactSupportComponent s₀ f Λ η =
        ∑ Λ ∈ Cx ∩ Px, (Λ.card : ℝ)⁻¹ * exactSupportComponent s₀ f Λ η := by
      refine (Finset.sum_subset Finset.inter_subset_right ?_).symm
      intro Λ hΛ hnot
      have hΛnotCx : Λ ∉ Cx := fun hc ↦ hnot (Finset.mem_inter.mpr ⟨hc, hΛ⟩)
      have hxΛ : x ∈ Λ := (Finset.mem_filter.mp hΛ).2
      have hgt : k < setDiam D Λ := by
        have := (mem_containingBoundedFinsets_iff hD k (Finset.singleton_nonempty x) Λ).not.mp
          hΛnotCx
        push Not at this
        exact this (Finset.singleton_subset_iff.mpr hxΛ)
      rw [hf Λ hgt, Pi.zero_apply, mul_zero]
    rw [h1, h2]
  rw [Finset.sum_congr rfl hnorm_eq]
  have hswap :
      ∑ x ∈ η.supp,
        ∑ Λ ∈ η.supp.powerset.filter (fun Λ ↦ x ∈ Λ),
          ((Λ.card : ℝ)⁻¹) * exactSupportComponent s₀ f Λ η =
      ∑ Λ ∈ η.supp.powerset,
        (∑ _ ∈ Λ, ((Λ.card : ℝ)⁻¹)) * exactSupportComponent s₀ f Λ η := by
    have h1 :
        ∑ x ∈ η.supp,
          ∑ Λ ∈ η.supp.powerset.filter (fun Λ ↦ x ∈ Λ),
            ((Λ.card : ℝ)⁻¹) * exactSupportComponent s₀ f Λ η =
        ∑ x ∈ η.supp, ∑ Λ ∈ η.supp.powerset,
          if x ∈ Λ then ((Λ.card : ℝ)⁻¹) * exactSupportComponent s₀ f Λ η else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_filter]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
    have hsub : Λ ⊆ η.supp := Finset.mem_powerset.mp hΛ
    rw [← Finset.sum_filter]
    have hfilt : η.supp.filter (fun x ↦ x ∈ Λ) = Λ := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
    rw [hfilt, ← Finset.sum_mul]
  rw [hswap]
  have hterm : ∀ Λ ∈ η.supp.powerset,
      (∑ _ ∈ Λ, ((Λ.card : ℝ)⁻¹)) * exactSupportComponent s₀ f Λ η =
        exactSupportComponent s₀ f Λ η := by
    intro Λ _
    by_cases hne : Λ = ∅
    · subst hne
      simp [hnorm]
    · have hpos : (0 : ℝ) < Λ.card := Nat.cast_pos.mpr (Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr hne))
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [Finset.sum_congr rfl hterm]
  exact congrFun (exactSupportSum_component s₀ f) η

/-- Proposition `prop: converse`: Every uniform function $F \in C^0_{\mathrm{unif}}(S^X_{s_0})$
is the sum of a uniformly local system $(f_x)_{x \in X}$ of functions on $S^X$. -/
theorem exists_uniformlyLocalSystem_sum {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) (F : UniformFunctionsModConst S X D s₀) :
    ∃ (R : ℝ) (f : X → Config S X → ℝ) (hf : IsUniformlyLocalWithRadius D R f),
      uniformlyLocalSumModConst hD s₀ hf = F := by
  obtain ⟨rep, hmk, hnorm⟩ := exists_normalized_rep_uniformFunctionsModConst F
  obtain ⟨k, _, hfk⟩ := (isUniform_iff_nat D rep.1).mp rep.2
  let f := uniformlyLocalDecomposition hD s₀ rep.1 k
  have hf := uniformlyLocalDecomposition_isLocalWithRadius hD s₀ rep.1 k
  refine ⟨(k : ℝ) + 1, f, hf, ?_⟩
  rw [← hmk]
  simp only [uniformlyLocalSumModConst]
  congr 1
  exact Subtype.ext (uniformlyLocalSum_decomposition hD s₀ hnorm hfk)

end UniformlyLocalSystems

end Papers.arxiv_2408_12886
