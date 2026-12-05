module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "On Uniform Functions on Configuration Spaces of Large Scale
Interacting Systems", arXiv:2408.12886, https://arxiv.org/abs/2408.12886,
DOI: 10.30757/ALEA.v23-25. Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_12886.Interactions

/-!
# Transition Digraph and Potential Differences of Uniform Functions

Defines the transition structure $(S^X, \Phi_E)$ on configuration spaces (`def: CSTS`) and
constructs the well-defined, base-state independent potential difference $f(\eta') - f(\eta)$
for any uniform function $f \in C^0_{\mathrm{unif}}(S^X)$ and configurations $\eta, \eta' \in S^X$
differing on finitely many vertices (`lem: difference`), following Section 3 of Bannai and Sasada,
*On Uniform Functions on Configuration Spaces of Large Scale Interacting Systems*.

## Main declarations

- `Papers.arxiv_2408_12886.transitionDigraph`,
  `Papers.arxiv_2408_12886.transitionDigraph_isSymmetric`: transition digraph $(S^X, \Phi_E)$
  induced by an interaction $(S, \phi)$ on $(X, E)$ (`def: CSTS`).
- `Papers.arxiv_2408_12886.configDiffSet`,
  `Papers.arxiv_2408_12886.configDiffSet_finite_of_reachable`: finite difference sets
  $\Delta_{\eta, \eta'}$ along transition paths.
- `Papers.arxiv_2408_12886.uniformDiffFun`, `Papers.arxiv_2408_12886.uniformDiff`,
  `Papers.arxiv_2408_12886.uniformDiff_localModConstToUniform`,
  `Papers.arxiv_2408_12886.uniformDiff_changeBaseModConst`,
  `Papers.arxiv_2408_12886.uniformDiff_trans`: base-state independent potential difference
  $f(\eta') - f(\eta)$ extending differences of local functions (`lem: difference`).

## Source correspondence

All references are to `_UniformFunctions_v1.6.tex`
(`arXiv:2408.12886`, Section 3):
- `\label{def: CSTS}`: `transitionDigraph`, `transitionDigraph_isSymmetric`.
- `\label{lem: difference}`: `configDiffSet`, `uniformDiffFun`, `uniformDiff`,
  `uniformDiff_localModConstToUniform`, `uniformDiff_changeBaseModConst`, `uniformDiff_trans`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_12886

open Finset Function Set Relation

section TransitionDigraph

variable {S X : Type*}

/-- Definition `def: CSTS`: The transition digraph $(S^X, \Phi_E)$ on the configuration space
$S^X$, where $(\eta, \eta') \in \Phi_E$ iff there exists an edge $(x, y) \in E$ with
$((\eta_x, \eta_y), (\eta'_x, \eta'_y)) \in \phi$ and $\eta_z = \eta'_z$ for all $z \neq x, y$.
-/
def transitionDigraph (D : Digraph X) (ϕ : Digraph (S × S)) : Digraph (Config S X) where
  Adj η η' := ∃ x y : X, D.Adj x y ∧ ϕ.Adj (η x, η y) (η' x, η' y) ∧
    ∀ z : X, z ≠ x → z ≠ y → η z = η' z

/-- When $(X, E)$ and $(S \times S, \phi)$ are symmetric digraphs, $(S^X, \Phi_E)$ is a symmetric
digraph (`def: CSTS`). -/
theorem transitionDigraph_isSymmetric {D : Digraph X} {ϕ : Digraph (S × S)}
    (_hD : D.IsSymmetric) (hϕ : IsInteraction ϕ) :
    (transitionDigraph D ϕ).IsSymmetric := by
  rintro η η' ⟨x, y, hadjD, hadjϕ, hrest⟩
  exact ⟨x, y, hadjD, hϕ hadjϕ, fun z hzx hzy ↦ (hrest z hzx hzy).symm⟩

/-- The set of sites $\Delta_{\eta, \eta'} = \{x \in X \mid \eta_x \neq \eta'_x\}$ where two
configurations differ (`lem: difference`). -/
def configDiffSet (η η' : Config S X) : Set X := {x | η x ≠ η' x}

@[simp, grind =]
theorem mem_configDiffSet_iff {η η' : Config S X} {x : X} :
    x ∈ configDiffSet η η' ↔ η x ≠ η' x := .rfl

@[simp]
theorem configDiffSet_self (η : Config S X) : configDiffSet η η = ∅ := by
  ext x
  simp

theorem configDiffSet_symm (η η' : Config S X) : configDiffSet η' η = configDiffSet η η' := by
  ext x
  simp [ne_comm]

theorem configDiffSet_trans_subset (η η' η'' : Config S X) :
    configDiffSet η η'' ⊆ configDiffSet η η' ∪ configDiffSet η' η'' := by
  intro x hx
  by_cases h1 : η x = η' x
  · right
    intro h2
    exact hx (h1.trans h2)
  · left
    exact h1

/-- Adjacent configurations in $(S^X, \Phi_E)$ differ at most at the two endpoints of an edge. -/
theorem configDiffSet_finite_of_adj {D : Digraph X} {ϕ : Digraph (S × S)}
    {η η' : Config S X} (h : (transitionDigraph D ϕ).Adj η η') :
    (configDiffSet η η').Finite := by
  rcases h with ⟨x, y, _, _, hrest⟩
  refine ({x, y} : Set X).toFinite.subset fun z hz ↦ ?_
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  exact hz (hrest z hnot.1 hnot.2)

/-- Configurations in the same connected component of $(S^X, \Phi_E)$ differ on at most finitely
many sites. -/
theorem configDiffSet_finite_of_reachable {D : Digraph X} {ϕ : Digraph (S × S)}
    {η η' : Config S X} (h : ReflTransGen (transitionDigraph D ϕ).Adj η η') :
    (configDiffSet η η').Finite := by
  induction h with
  | refl => simp
  | @tail b c _ hbc ih =>
    exact (ih.union (configDiffSet_finite_of_adj hbc)).subset (configDiffSet_trans_subset _ _ _)

/-- A walk in $(S^X, \Phi_E)$ starting in $S^X_*$ stays entirely inside $S^X_*$. -/
theorem finiteSupport_of_reachable {D : Digraph X} {ϕ : Digraph (S × S)} {s₀ : S}
    {η η' : Config S X} (hsupp : (configSupport s₀ η).Finite)
    (hreach : ReflTransGen (transitionDigraph D ϕ).Adj η η') :
    (configSupport s₀ η').Finite := by
  have hsub : configSupport s₀ η' ⊆ configSupport s₀ η ∪ configDiffSet η η' := by
    intro z hz
    by_cases heq : η z = η' z
    · left
      rw [mem_configSupport_iff, heq]
      exact hz
    · right
      exact heq
  exact (hsupp.union (configDiffSet_finite_of_reachable hreach)).subset hsub

end TransitionDigraph

section UniformDifference

variable {S X : Type*}

/-- Finite family of bounded-diameter subsets $\Lambda \in \mathscr{I}_k$ intersecting a finite
set $A \subset X$. -/
noncomputable def intersectingBoundedFinsets {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (k : ℕ) (A : Finset X) : Finset (Finset X) := by
  classical
  exact A.biUnion fun a ↦ containingBoundedFinsets hD k (Finset.singleton_nonempty a)

@[simp]
theorem mem_intersectingBoundedFinsets_iff {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (k : ℕ) (A : Finset X) (Λ : Finset X) :
    Λ ∈ intersectingBoundedFinsets hD k A ↔ setDiam D Λ ≤ k ∧ ∃ a ∈ A, a ∈ Λ := by
  classical
  simp only [intersectingBoundedFinsets, Finset.mem_biUnion,
    mem_containingBoundedFinsets_iff hD k, Finset.singleton_subset_iff]
  exact ⟨fun ⟨a, haA, haΛ, hdiam⟩ ↦ ⟨hdiam, a, haA, haΛ⟩,
    fun ⟨hdiam, a, haA, haΛ⟩ ↦ ⟨a, haA, haΛ, hdiam⟩⟩

/-- Potential difference $f(\eta') - f(\eta)$ computed at integer diameter cutoff $k$ using
base state $s_0$ (`lem: difference`, equation `eq: difference`). -/
noncomputable def uniformDiffWithCutoff {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) (f : FiniteSupportConfig S X s₀ → ℝ) (k : ℕ)
    (η η' : Config S X) (hfin : (configDiffSet η η').Finite) : ℝ :=
  ∑ Λ ∈ intersectingBoundedFinsets hD k hfin.toFinset,
    (extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η' -
      extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η)

theorem uniformDiffWithCutoff_def {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) (f : FiniteSupportConfig S X s₀ → ℝ) (k : ℕ)
    (η η' : Config S X) (hfin : (configDiffSet η η').Finite) :
    uniformDiffWithCutoff hD s₀ f k η η' hfin =
      ∑ Λ ∈ intersectingBoundedFinsets hD k hfin.toFinset,
        (extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η' -
          extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η) := rfl

theorem uniformDiffWithCutoff_eq_of_le {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) {f : FiniteSupportConfig S X s₀ → ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hf : ∀ Λ : Finset X, k₁ < setDiam D Λ → exactSupportComponent s₀ f Λ = 0)
    (η η' : Config S X) (hfin : (configDiffSet η η').Finite) :
    uniformDiffWithCutoff hD s₀ f k₁ η η' hfin =
      uniformDiffWithCutoff hD s₀ f k₂ η η' hfin := by
  classical
  simp only [uniformDiffWithCutoff]
  refine Finset.sum_subset ?_ ?_
  · intro Λ hΛ
    obtain ⟨hdiam, hinter⟩ := (mem_intersectingBoundedFinsets_iff hD k₁ hfin.toFinset Λ).mp hΛ
    exact (mem_intersectingBoundedFinsets_iff hD k₂ hfin.toFinset Λ).mpr ⟨hdiam.trans hk, hinter⟩
  · intro Λ hΛ hnot
    obtain ⟨_, hinter⟩ := (mem_intersectingBoundedFinsets_iff hD k₂ hfin.toFinset Λ).mp hΛ
    have hgt : k₁ < setDiam D Λ := by
      have := (mem_intersectingBoundedFinsets_iff hD k₁ hfin.toFinset Λ).not.mp hnot
      push Not at this
      by_contra hle
      push Not at hle
      obtain ⟨a, haA, haΛ⟩ := hinter
      exact this hle a haA haΛ
    simp [hf Λ hgt, extendLocalToConfig_def]

/-- Lemma `lem: difference`: Well-defined potential difference $f(\eta') - f(\eta)$ for a
uniform function $f \in C_{\mathrm{unif}}(S^X_{s_0})$ and configurations $\eta, \eta' \in S^X$
with $\Delta_{\eta, \eta'}$ finite. -/
noncomputable def uniformDiffFun (D : Digraph X) (hD : IsConnectedLocallyFinite D)
    (s₀ : S) (f : FiniteSupportConfig S X s₀ → ℝ)
    (η η' : Config S X) (hfin : (configDiffSet η η').Finite) : ℝ := by
  classical
  exact if h : IsUniform D f then
    uniformDiffWithCutoff hD s₀ f (Nat.find ((isUniform_iff_nat D f).mp h)) η η' hfin
  else 0

theorem uniformDiffFun_eq_withCutoff {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) {f : FiniteSupportConfig S X s₀ → ℝ} {k : ℕ} (hk : 0 < k)
    (hf : ∀ Λ : Finset X, k < setDiam D Λ → exactSupportComponent s₀ f Λ = 0)
    (η η' : Config S X) (hfin : (configDiffSet η η').Finite) :
    uniformDiffFun D hD s₀ f η η' hfin = uniformDiffWithCutoff hD s₀ f k η η' hfin := by
  classical
  have hunif : IsUniform D f := (isUniform_iff_nat D f).mpr ⟨k, hk, hf⟩
  simp only [uniformDiffFun, dite_eq_left hunif]
  let k₀ := Nat.find ((isUniform_iff_nat D f).mp hunif)
  have hk₀ := Nat.find_spec ((isUniform_iff_nat D f).mp hunif)
  have hk₀_le : k₀ ≤ k := Nat.find_le ⟨hk, hf⟩
  exact uniformDiffWithCutoff_eq_of_le hD s₀ hk₀_le hk₀.2 η η' hfin

/-- On $S^X_*$, `uniformDiffFun` agrees with the ordinary difference $f(\eta') - f(\eta)$. -/
theorem uniformDiffFun_eq_sub_of_finiteSupport {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) {f : FiniteSupportConfig S X s₀ → ℝ} (hf : IsUniform D f)
    (η η' : FiniteSupportConfig S X s₀) :
    uniformDiffFun D hD s₀ f η.1 η'.1
      ((η.2.union η'.2).subset fun z hz ↦ by
        by_cases h1 : η.1 z = s₀
        · right
          rw [mem_configSupport_iff]
          exact fun h2 ↦ hz (h1.trans h2.symm)
        · left
          exact h1) =
      f η' - f η := by
  classical
  let hfin : (configDiffSet η.1 η'.1).Finite :=
    (η.2.union η'.2).subset fun z hz ↦ by
      by_cases h1 : η.1 z = s₀
      · right
        rw [mem_configSupport_iff]
        exact fun h2 ↦ hz (h1.trans h2.symm)
      · left
        exact h1
  obtain ⟨k, hk, hfk⟩ := (isUniform_iff_nat D f).mp hf
  rw [uniformDiffFun_eq_withCutoff hD s₀ hk hfk]
  let B : Finset X := η.supp ∪ η'.supp
  have hf_eta : f η = ∑ Λ ∈ B.powerset, exactSupportComponent s₀ f Λ η := by
    have h1 := congrFun (exactSupportSum_component s₀ f) η
    rw [← h1, exactSupportSum_eq_sum_powerset (exactSupportComponent_isExactSupport s₀ f) η
      Finset.subset_union_left]
  have hf_eta' : f η' = ∑ Λ ∈ B.powerset, exactSupportComponent s₀ f Λ η' := by
    have h1 := congrFun (exactSupportSum_component s₀ f) η'
    rw [← h1, exactSupportSum_eq_sum_powerset (exactSupportComponent_isExactSupport s₀ f) η'
      Finset.subset_union_right]
  rw [hf_eta', hf_eta, ← Finset.sum_sub_distrib, uniformDiffWithCutoff]
  let I := intersectingBoundedFinsets hD k hfin.toFinset
  have h1 :
      ∑ Λ ∈ I,
        (extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η'.1 -
          extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η.1) =
      ∑ Λ ∈ I ∩ B.powerset,
        (exactSupportComponent s₀ f Λ η' - exactSupportComponent s₀ f Λ η) := by
    have hsub1 :
        ∑ Λ ∈ I,
          (extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η'.1 -
            extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η.1) =
        ∑ Λ ∈ I ∩ B.powerset,
          (extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η'.1 -
            extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η.1) := by
      refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
      intro Λ hΛ hnot
      have hnotB : ¬ (Λ ⊆ B) := by
        intro hsub
        exact hnot (Finset.mem_inter.mpr ⟨hΛ, Finset.mem_powerset.mpr hsub⟩)
      have hnot_eta : ¬ (Λ ⊆ η.supp) := fun h ↦ hnotB (h.trans Finset.subset_union_left)
      have hnot_eta' : ¬ (Λ ⊆ η'.supp) := fun h ↦ hnotB (h.trans Finset.subset_union_right)
      have hzero1 : extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η.1 = 0 := by
        rw [extendLocalToConfig_def]
        refine (exactSupportComponent_isExactSupport s₀ f Λ).apply_eq_zero_of_not_subset ?_
        intro hsub
        apply hnot_eta
        intro z hz
        have hz1 := hsub hz
        rw [FiniteSupportConfig.mem_supp_iff, restrictFinsetToFinite_coe] at hz1
        rw [FiniteSupportConfig.mem_supp_iff]
        have hz2 : z ∈ (Λ : Set X) := hz
        simpa [hz2] using hz1
      have hzero2 : extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η'.1 = 0 := by
        rw [extendLocalToConfig_def]
        refine (exactSupportComponent_isExactSupport s₀ f Λ).apply_eq_zero_of_not_subset ?_
        intro hsub
        apply hnot_eta'
        intro z hz
        have hz1 := hsub hz
        rw [FiniteSupportConfig.mem_supp_iff, restrictFinsetToFinite_coe] at hz1
        rw [FiniteSupportConfig.mem_supp_iff]
        have hz2 : z ∈ (Λ : Set X) := hz
        simpa [hz2] using hz1
      rw [hzero1, hzero2, sub_self]
    rw [hsub1]
    refine Finset.sum_congr rfl fun Λ _ ↦ ?_
    rw [extendLocalToConfig_apply_finite (exactSupportComponent_isExactSupport s₀ f Λ).1 η',
      extendLocalToConfig_apply_finite (exactSupportComponent_isExactSupport s₀ f Λ).1 η]
  have h2 :
      ∑ Λ ∈ B.powerset, (exactSupportComponent s₀ f Λ η' - exactSupportComponent s₀ f Λ η) =
      ∑ Λ ∈ I ∩ B.powerset,
        (exactSupportComponent s₀ f Λ η' - exactSupportComponent s₀ f Λ η) := by
    refine (Finset.sum_subset Finset.inter_subset_right ?_).symm
    intro Λ hΛ hnot
    have hnotI : Λ ∉ I := fun hI ↦ hnot (Finset.mem_inter.mpr ⟨hI, hΛ⟩)
    by_cases hdiam : setDiam D Λ ≤ k
    · have hdisj : ¬ ∃ a ∈ hfin.toFinset, a ∈ Λ := by
        rintro ⟨a, haA, haΛ⟩
        exact hnotI ((mem_intersectingBoundedFinsets_iff hD k hfin.toFinset Λ).mpr
          ⟨hdiam, a, haA, haΛ⟩)
      have hagree : ∀ z ∈ (Λ : Set X), η.1 z = η'.1 z := by
        intro z hz
        by_contra hne
        apply hdisj
        refine ⟨z, ?_, hz⟩
        rw [Set.Finite.mem_toFinset]
        exact hne
      have heq := (exactSupportComponent_isExactSupport s₀ f Λ).1 η η' hagree
      rw [heq, sub_self]
    · have hgt : k < setDiam D Λ := Nat.lt_of_not_le hdiam
      simp [hfk Λ hgt]
  rw [h1, h2]

theorem uniformDiffFun_add {D : Digraph X} (hD : IsConnectedLocallyFinite D) (s₀ : S)
    {f g : FiniteSupportConfig S X s₀ → ℝ} (hf : IsUniform D f) (hg : IsUniform D g)
    (η η' : Config S X) (hfin : (configDiffSet η η').Finite) :
    uniformDiffFun D hD s₀ (f + g) η η' hfin =
      uniformDiffFun D hD s₀ f η η' hfin + uniformDiffFun D hD s₀ g η η' hfin := by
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
  rw [uniformDiffFun_eq_withCutoff hD s₀ hk hfgk,
    uniformDiffFun_eq_withCutoff hD s₀ hk hfk',
    uniformDiffFun_eq_withCutoff hD s₀ hk hgk']
  simp only [uniformDiffWithCutoff, exactSupportComponent_add, extendLocalToConfig_def,
    Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  ring

theorem uniformDiffFun_smul {D : Digraph X} (hD : IsConnectedLocallyFinite D) (s₀ : S)
    (c : ℝ) {f : FiniteSupportConfig S X s₀ → ℝ} (hf : IsUniform D f)
    (η η' : Config S X) (hfin : (configDiffSet η η').Finite) :
    uniformDiffFun D hD s₀ (c • f) η η' hfin =
      c * uniformDiffFun D hD s₀ f η η' hfin := by
  obtain ⟨k, hk, hfk⟩ := (isUniform_iff_nat D f).mp hf
  have hcfk : ∀ Λ, k < setDiam D Λ → exactSupportComponent s₀ (c • f) Λ = 0 := by
    intro Λ h
    rw [exactSupportComponent_smul, hfk Λ h, smul_zero]
  rw [uniformDiffFun_eq_withCutoff hD s₀ hk hcfk,
    uniformDiffFun_eq_withCutoff hD s₀ hk hfk]
  simp only [uniformDiffWithCutoff, exactSupportComponent_smul, extendLocalToConfig_def,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  ring

theorem uniformDiffFun_const {D : Digraph X} (hD : IsConnectedLocallyFinite D) (s₀ : S)
    (c : ℝ) (η η' : Config S X) (hfin : (configDiffSet η η').Finite) :
    uniformDiffFun D hD s₀ (fun _ : FiniteSupportConfig S X s₀ ↦ c) η η' hfin = 0 := by
  have hc : IsExactSupport s₀ ∅ (fun _ : FiniteSupportConfig S X s₀ ↦ c) :=
    isExactSupport_empty_iff.mpr ⟨c, rfl⟩
  rw [uniformDiffFun_eq_withCutoff hD s₀ zero_lt_one
    (fun Λ hΛ ↦ exactSupportComponent_of_isExactSupport_ne hc (by
      rintro rfl; simp [setDiam_def] at hΛ))]
  simp only [uniformDiffWithCutoff]
  refine Finset.sum_eq_zero fun Λ hΛ ↦ ?_
  obtain ⟨_, a, _, haΛ⟩ := (mem_intersectingBoundedFinsets_iff hD 1 hfin.toFinset Λ).mp hΛ
  have hne : Λ ≠ ∅ := by
    rintro rfl
    simp at haΛ
  rw [exactSupportComponent_of_isExactSupport_ne hc hne]
  simp [extendLocalToConfig_def]

/-- Linear functional $f \mapsto f(\eta') - f(\eta)$ on $C_{\mathrm{unif}}(S^X_{s_0})$ for a pair
$(\eta, \eta')$ with finite difference set $\Delta_{\eta, \eta'}$. -/
noncomputable def uniformDiffLinear {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) (η η' : Config S X) (hfin : (configDiffSet η η').Finite) :
    uniformFunctions S X D s₀ →ₗ[ℝ] ℝ where
  toFun f := uniformDiffFun D hD s₀ f.1 η η' hfin
  map_add' f g := uniformDiffFun_add hD s₀ f.2 g.2 η η' hfin
  map_smul' c f := uniformDiffFun_smul hD s₀ c f.2 η η' hfin

/-- Lemma `lem: difference`: The well-defined $\mathbb{R}$-linear difference map
$C^0_{\mathrm{unif}}(S^X_{s_0}) \to \mathbb{R}$, $f \mapsto f(\eta') - f(\eta)$, for any
$\eta, \eta' \in S^X$ with $\Delta_{\eta, \eta'}$ finite. -/
noncomputable def uniformDiff {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) (η η' : Config S X) (hfin : (configDiffSet η η').Finite) :
    UniformFunctionsModConst S X D s₀ →ₗ[ℝ] ℝ :=
  (Submodule.liftQ (constUniformSubmodule S X D s₀) (uniformDiffLinear hD s₀ η η' hfin)
    (by
      rintro f hf
      rw [mem_constUniformSubmodule_iff] at hf
      rcases hf with ⟨c, hc⟩
      rw [LinearMap.mem_ker]
      change uniformDiffFun D hD s₀ f.1 η η' hfin = 0
      rw [hc]
      exact uniformDiffFun_const hD s₀ c η η' hfin) :
    UniformFunctionsModConst S X D s₀ →ₗ[ℝ] ℝ)

@[simp]
theorem uniformDiff_mk {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) (η η' : Config S X) (hfin : (configDiffSet η η').Finite)
    (f : uniformFunctions S X D s₀) :
    uniformDiff hD s₀ η η' hfin (Submodule.Quotient.mk f) =
      uniformDiffFun D hD s₀ f.1 η η' hfin := rfl

/-- Localization lemma: if `B : Finset X` contains all sets in `intersectingBoundedFinsets hD k
hfin.toFinset`, then `uniformDiffWithCutoff hD s₀ f k η η' hfin` equals the finite-support
difference `f (η'|_B) - f (η|_B)`. -/
theorem uniformDiffWithCutoff_eq_sub_restrict {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) {f : FiniteSupportConfig S X s₀ → ℝ} {k : ℕ} (hk : 0 < k)
    (hf : ∀ Λ : Finset X, k < setDiam D Λ → exactSupportComponent s₀ f Λ = 0)
    (η η' : Config S X) (hfin : (configDiffSet η η').Finite) (B : Finset X)
    (hB : ∀ Λ ∈ intersectingBoundedFinsets hD k hfin.toFinset, Λ ⊆ B) :
    uniformDiffWithCutoff hD s₀ f k η η' hfin =
      f (restrictFinsetToFinite s₀ B η') - f (restrictFinsetToFinite s₀ B η) := by
  have hunif : IsUniform D f := (isUniform_iff_nat D f).mpr ⟨k, hk, hf⟩
  let η₀ := restrictFinsetToFinite s₀ B η
  let η'₀ := restrictFinsetToFinite s₀ B η'
  have hdiff_sub : configDiffSet η₀.1 η'₀.1 ⊆ configDiffSet η η' := by
    intro z hz
    by_cases hzB : z ∈ (B : Set X)
    · simpa [η₀, η'₀, hzB] using hz
    · exfalso
      apply hz
      simp [η₀, η'₀, hzB]
  have hfin0 : (configDiffSet η₀.1 η'₀.1).Finite := hfin.subset hdiff_sub
  have hcut_eq : uniformDiffWithCutoff hD s₀ f k η η' hfin =
      uniformDiffWithCutoff hD s₀ f k η₀.1 η'₀.1 hfin0 := by
    classical
    simp only [uniformDiffWithCutoff]
    have hsub_fin :
        intersectingBoundedFinsets hD k hfin0.toFinset ⊆
          intersectingBoundedFinsets hD k hfin.toFinset := by
      intro Λ hΛ
      obtain ⟨hdiam, a, haA, haΛ⟩ :=
        (mem_intersectingBoundedFinsets_iff hD k hfin0.toFinset Λ).mp hΛ
      rw [Set.Finite.mem_toFinset] at haA
      refine (mem_intersectingBoundedFinsets_iff hD k hfin.toFinset Λ).mpr ⟨hdiam, a, ?_, haΛ⟩
      rw [Set.Finite.mem_toFinset]
      exact hdiff_sub haA
    have hcongr :
        ∑ Λ ∈ intersectingBoundedFinsets hD k hfin0.toFinset,
          (extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η'₀.1 -
            extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η₀.1) =
        ∑ Λ ∈ intersectingBoundedFinsets hD k hfin0.toFinset,
          (extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η' -
            extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η) := by
      refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
      have hΛB : Λ ⊆ B := hB Λ (hsub_fin hΛ)
      have h1 : extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η'₀.1 =
          extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η' := by
        apply (extendLocalToConfig_isLocalOn Λ (exactSupportComponent s₀ f Λ))
        intro z hz
        have hzB : z ∈ (B : Set X) := hΛB hz
        simp [η'₀, hzB]
      have h2 : extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η₀.1 =
          extendLocalToConfig Λ (exactSupportComponent s₀ f Λ) η := by
        apply (extendLocalToConfig_isLocalOn Λ (exactSupportComponent s₀ f Λ))
        intro z hz
        have hzB : z ∈ (B : Set X) := hΛB hz
        simp [η₀, hzB]
      rw [h1, h2]
    rw [hcongr]
    refine (Finset.sum_subset hsub_fin ?_).symm
    intro Λ hΛ hnot
    obtain ⟨hdiam, a, haA, haΛ⟩ :=
      (mem_intersectingBoundedFinsets_iff hD k hfin.toFinset Λ).mp hΛ
    rw [Set.Finite.mem_toFinset] at haA
    have hΛB : Λ ⊆ B := hB Λ hΛ
    have haB : a ∈ (B : Set X) := hΛB haΛ
    have ha0 : a ∈ hfin0.toFinset := by
      rw [Set.Finite.mem_toFinset, mem_configDiffSet_iff]
      simpa [η₀, η'₀, haB] using haA
    exact False.elim (hnot ((mem_intersectingBoundedFinsets_iff hD k hfin0.toFinset Λ).mpr
      ⟨hdiam, a, ha0, haΛ⟩))
  rw [hcut_eq, ← uniformDiffFun_eq_withCutoff hD s₀ hk hf]
  exact uniformDiffFun_eq_sub_of_finiteSupport hD s₀ hunif η₀ η'₀

/-- Lemma `lem: difference`: `uniformDiff` extends the difference $g(\eta') - g(\eta)$ of local
functions $g \in C^0_{\mathrm{loc}}(S^X)$. -/
theorem uniformDiff_localModConstToUniform {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) (g : localFunctions S X) (η η' : Config S X) (hfin : (configDiffSet η η').Finite) :
    uniformDiff hD s₀ η η' hfin
      (localModConstToUniform D hD.isStronglyConnected s₀ (Submodule.Quotient.mk g)) =
      g.1 η' - g.1 η := by
  classical
  obtain ⟨Λ₀, hΛ₀⟩ := g.2
  let k : ℕ := setDiam D Λ₀ + 1
  have hk : 0 < k := Nat.succ_pos _
  have hfk : ∀ Λ : Finset X, k < setDiam D Λ →
      exactSupportComponent s₀ (restrictToFiniteConfig s₀ g.1) Λ = 0 := by
    intro Λ hΛ
    have hnot : ¬ (Λ ⊆ Λ₀) := by
      intro hsub
      have hle : setDiam D Λ ≤ setDiam D Λ₀ := by
        rw [← Nat.cast_le (α := ℕ∞), natCast_setDiam_eq_setEdiam hD.isStronglyConnected,
          natCast_setDiam_eq_setEdiam hD.isStronglyConnected]
        exact setEdiam_mono hsub
      omega
    exact exactSupportComponent_eq_zero_of_isFiniteLocalOn hΛ₀.restrictToFiniteConfig hnot
  let I := intersectingBoundedFinsets hD k hfin.toFinset
  let B : Finset X := Λ₀ ∪ I.biUnion id
  have hB : ∀ Λ ∈ I, Λ ⊆ B := by
    intro Λ hΛ
    exact (Finset.subset_biUnion_of_mem id hΛ).trans Finset.subset_union_right
  rw [localModConstToUniform_mk, uniformDiff_mk, localToUniform_apply_coe,
    uniformDiffFun_eq_withCutoff hD s₀ hk hfk,
    uniformDiffWithCutoff_eq_sub_restrict hD s₀ hk hfk η η' hfin B hB]
  simp only [restrictToFiniteConfig_apply, restrictFinsetToFinite_coe]
  have heq1 : g.1 (restrictConfig s₀ (B : Set X) η') = g.1 η' := by
    apply hΛ₀
    intro z hz
    have hzB : z ∈ (B : Set X) := Finset.mem_coe.mpr (Finset.mem_union_left _ hz)
    simp [hzB]
  have heq2 : g.1 (restrictConfig s₀ (B : Set X) η) = g.1 η := by
    apply hΛ₀
    intro z hz
    have hzB : z ∈ (B : Set X) := Finset.mem_coe.mpr (Finset.mem_union_left _ hz)
    simp [hzB]
  rw [heq1, heq2]

/-- Lemma `lem: difference`: `uniformDiff` is independent of the choice of base state $s_0 \in S$.
-/
theorem uniformDiff_changeBaseModConst {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ s₁ : S) (F : UniformFunctionsModConst S X D s₀)
    (η η' : Config S X) (hfin : (configDiffSet η η').Finite) :
    uniformDiff hD s₁ η η' hfin (changeBaseModConstEquiv hD s₀ s₁ F) =
      uniformDiff hD s₀ η η' hfin F := by
  classical
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ F
  obtain ⟨k, hk, hfk⟩ := (isUniform_iff_nat D f.1).mp f.2
  have hcb_cut : ∀ Λ' : Finset X, k < setDiam D Λ' →
      exactSupportComponent s₁ (changeBaseFun D s₀ s₁ f.1) Λ' = 0 := by
    intro Λ' hΛ'
    rw [changeBaseFun_exactSupportComponent hD s₀ s₁ hk hfk Λ']
    exact changeBaseComponent_eq_zero_of_gt hD s₀ s₁ f.1 k hΛ'
  let I := intersectingBoundedFinsets hD k hfin.toFinset
  let B : Finset X := hfin.toFinset ∪ I.biUnion id
  have hB : ∀ Λ ∈ I, Λ ⊆ B := by
    intro Λ hΛ
    exact (Finset.subset_biUnion_of_mem id hΛ).trans Finset.subset_union_right
  rw [changeBaseModConstEquiv_apply, changeBaseModConst_mk, uniformDiff_mk, uniformDiff_mk,
    changeBase_apply_coe,
    uniformDiffFun_eq_withCutoff hD s₁ hk hcb_cut,
    uniformDiffFun_eq_withCutoff hD s₀ hk hfk,
    uniformDiffWithCutoff_eq_sub_restrict hD s₁ hk hcb_cut η η' hfin B hB,
    uniformDiffWithCutoff_eq_sub_restrict hD s₀ hk hfk η η' hfin B hB]
  let η₀ := restrictFinsetToFinite s₀ B η
  let η'₀ := restrictFinsetToFinite s₀ B η'
  let η₁ := restrictFinsetToFinite s₁ B η
  let η'₁ := restrictFinsetToFinite s₁ B η'
  have hf_sub : f.1 η'₀ - f.1 η₀ =
      ∑ Λ ∈ B.powerset,
        (exactSupportComponent s₀ f.1 Λ η'₀ - exactSupportComponent s₀ f.1 Λ η₀) := by
    have h1 := congrFun (exactSupportSum_component s₀ f.1) η'₀
    have h2 := congrFun (exactSupportSum_component s₀ f.1) η₀
    have hsupp1 : η'₀.supp ⊆ B := by
      intro z hz
      rw [FiniteSupportConfig.mem_supp_iff, restrictFinsetToFinite_coe] at hz
      by_contra hnot
      have hnot' : z ∉ (B : Set X) := hnot
      exact hz (restrictConfig_of_notMem hnot')
    have hsupp0 : η₀.supp ⊆ B := by
      intro z hz
      rw [FiniteSupportConfig.mem_supp_iff, restrictFinsetToFinite_coe] at hz
      by_contra hnot
      have hnot' : z ∉ (B : Set X) := hnot
      exact hz (restrictConfig_of_notMem hnot')
    rw [← h1, ← h2,
      exactSupportSum_eq_sum_powerset (exactSupportComponent_isExactSupport s₀ f.1) η'₀ hsupp1,
      exactSupportSum_eq_sum_powerset (exactSupportComponent_isExactSupport s₀ f.1) η₀ hsupp0,
      Finset.sum_sub_distrib]
  have hcb_sub : changeBaseFun D s₀ s₁ f.1 η'₁ - changeBaseFun D s₀ s₁ f.1 η₁ =
      ∑ Λ' ∈ B.powerset,
        (changeBaseComponent D s₀ s₁ f.1 k Λ' η'₁ - changeBaseComponent D s₀ s₁ f.1 k Λ' η₁) := by
    rw [changeBaseFun_eq_exactSupportSum hD s₀ s₁ hk hfk]
    have hsupp1 : η'₁.supp ⊆ B := by
      intro z hz
      rw [FiniteSupportConfig.mem_supp_iff, restrictFinsetToFinite_coe] at hz
      by_contra hnot
      have hnot' : z ∉ (B : Set X) := hnot
      exact hz (restrictConfig_of_notMem hnot')
    have hsupp0 : η₁.supp ⊆ B := by
      intro z hz
      rw [FiniteSupportConfig.mem_supp_iff, restrictFinsetToFinite_coe] at hz
      by_contra hnot
      have hnot' : z ∉ (B : Set X) := hnot
      exact hz (restrictConfig_of_notMem hnot')
    rw [exactSupportSum_eq_sum_powerset (changeBaseComponent_isExactSupport hD s₀ s₁ f.1 k) η'₁
        hsupp1,
      exactSupportSum_eq_sum_powerset (changeBaseComponent_isExactSupport hD s₀ s₁ f.1 k) η₁
        hsupp0,
      Finset.sum_sub_distrib]
  rw [hcb_sub, hf_sub]
  have hterm_cb : ∀ Λ' ∈ B.powerset,
      changeBaseComponent D s₀ s₁ f.1 k Λ' η'₁ - changeBaseComponent D s₀ s₁ f.1 k Λ' η₁ =
      ∑ Λ ∈ B.powerset,
        (exactSupportComponent s₁
            (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f.1 Λ)) Λ' η'₁ -
          exactSupportComponent s₁
            (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f.1 Λ)) Λ' η₁) := by
    intro Λ' hΛ'
    by_cases hne : Λ'.Nonempty
    · rw [changeBaseComponent_nonempty_eq_sum_finset hD s₀ s₁ f.1 k hne, Finset.sum_apply,
        Finset.sum_apply, ← Finset.sum_sub_distrib]
      let F := containingBoundedFinsets hD k hne
      have h1 :
          ∑ Λ ∈ F,
            (exactSupportComponent s₁
                (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f.1 Λ)) Λ' η'₁ -
              exactSupportComponent s₁
                (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f.1 Λ)) Λ' η₁) =
          ∑ Λ ∈ F ∩ B.powerset,
            (exactSupportComponent s₁
                (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f.1 Λ)) Λ' η'₁ -
              exactSupportComponent s₁
                (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f.1 Λ)) Λ' η₁) := by
        refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
        intro Λ hΛ hnot
        have hnotB : ¬ (Λ ⊆ B) := by
          intro hsub
          exact hnot (Finset.mem_inter.mpr ⟨hΛ, Finset.mem_powerset.mpr hsub⟩)
        obtain ⟨hsubΛ', hdiam⟩ := (mem_containingBoundedFinsets_iff hD k hne Λ).mp hΛ
        have hdisj : ¬ ∃ a ∈ hfin.toFinset, a ∈ Λ := by
          rintro ⟨a, haA, haΛ⟩
          have hmemI : Λ ∈ I :=
            (mem_intersectingBoundedFinsets_iff hD k hfin.toFinset Λ).mpr ⟨hdiam, a, haA, haΛ⟩
          exact hnotB (hB Λ hmemI)
        have hagree : ∀ z ∈ (Λ : Set X), η₁.1 z = η'₁.1 z := by
          intro z hz
          by_cases hzB : z ∈ (B : Set X)
          · simp only [η₁, η'₁, restrictFinsetToFinite_coe, restrictConfig_of_mem hzB]
            by_contra hne_z
            apply hdisj
            refine ⟨z, ?_, hz⟩
            rw [Set.Finite.mem_toFinset]
            exact hne_z
          · simp [η₁, η'₁, hzB]
        have heq := (exactSupportComponent_isExactSupport s₁
          (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f.1 Λ)) Λ').1 η₁ η'₁
          (fun z hz ↦ hagree z (hsubΛ' hz))
        rw [heq, sub_self]
      have h2 :
          ∑ Λ ∈ B.powerset,
            (exactSupportComponent s₁
                (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f.1 Λ)) Λ' η'₁ -
              exactSupportComponent s₁
                (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f.1 Λ)) Λ' η₁) =
          ∑ Λ ∈ F ∩ B.powerset,
            (exactSupportComponent s₁
                (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f.1 Λ)) Λ' η'₁ -
              exactSupportComponent s₁
                (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f.1 Λ)) Λ' η₁) := by
        refine (Finset.sum_subset Finset.inter_subset_right ?_).symm
        intro Λ hΛ hnot
        have hnotF : Λ ∉ F := fun hF ↦ hnot (Finset.mem_inter.mpr ⟨hF, hΛ⟩)
        by_cases hsub' : Λ' ⊆ Λ
        · have hgt : k < setDiam D Λ := by
            have := (mem_containingBoundedFinsets_iff hD k hne Λ).not.mp hnotF
            push Not at this
            exact this hsub'
          rw [hfk Λ hgt]
          have he0 : embedLocalToBase s₀ s₁ Λ (0 : FiniteSupportConfig S X s₀ → ℝ) = 0 := rfl
          simp [he0]
        · simp [exactSupportComponent_eq_zero_of_isFiniteLocalOn
            (embedLocalToBase_isFiniteLocalOn s₀ s₁ Λ _) hsub']
      rw [h1, h2]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp [embedLocalToBase_def]
  rw [Finset.sum_congr rfl hterm_cb, Finset.sum_comm]
  refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
  have hsum1 := congrFun (sum_exactSupportComponent_eq_restrictOp s₁
    (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f.1 Λ)) B) η'₁
  have hsum0 := congrFun (sum_exactSupportComponent_eq_restrictOp s₁
    (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f.1 Λ)) B) η₁
  have hlocB : IsFiniteLocalOn (B : Set X)
      (embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f.1 Λ)) :=
    (embedLocalToBase_isFiniteLocalOn s₀ s₁ Λ _).mono
      (Finset.coe_subset.mpr (Finset.mem_powerset.mp hΛ))
  rw [restrictOp_eq_self_of_isFiniteLocalOn hlocB] at hsum1 hsum0
  simp only [Finset.sum_apply] at hsum1 hsum0
  rw [Finset.sum_sub_distrib, hsum1, hsum0]
  have heq1 : embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f.1 Λ) η'₁ =
      exactSupportComponent s₀ f.1 Λ η'₀ := by
    simp only [embedLocalToBase_def]
    apply (exactSupportComponent_isExactSupport s₀ f.1 Λ).1
    intro z hz
    have hzB : z ∈ (B : Set X) := Finset.mem_powerset.mp hΛ hz
    have hzΛ : z ∈ (Λ : Set X) := hz
    simp [η'₁, η'₀, hzB, hzΛ]
  have heq0 : embedLocalToBase s₀ s₁ Λ (exactSupportComponent s₀ f.1 Λ) η₁ =
      exactSupportComponent s₀ f.1 Λ η₀ := by
    simp only [embedLocalToBase_def]
    apply (exactSupportComponent_isExactSupport s₀ f.1 Λ).1
    intro z hz
    have hzB : z ∈ (B : Set X) := Finset.mem_powerset.mp hΛ hz
    have hzΛ : z ∈ (Λ : Set X) := hz
    simp [η₁, η₀, hzB, hzΛ]
  rw [heq1, heq0]

/-- Additivity of `uniformDiff` along triples with finite difference sets. -/
theorem uniformDiff_trans {D : Digraph X} (hD : IsConnectedLocallyFinite D) (s₀ : S)
    (F : UniformFunctionsModConst S X D s₀) (η η' η'' : Config S X)
    (h1 : (configDiffSet η η').Finite) (h2 : (configDiffSet η' η'').Finite) :
    uniformDiff hD s₀ η η'' ((h1.union h2).subset (configDiffSet_trans_subset η η' η'')) F =
      uniformDiff hD s₀ η η' h1 F + uniformDiff hD s₀ η' η'' h2 F := by
  classical
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ F
  obtain ⟨k, hk, hfk⟩ := (isUniform_iff_nat D f.1).mp f.2
  let h3 := (h1.union h2).subset (configDiffSet_trans_subset η η' η'')
  let I1 := intersectingBoundedFinsets hD k h1.toFinset
  let I2 := intersectingBoundedFinsets hD k h2.toFinset
  let I3 := intersectingBoundedFinsets hD k h3.toFinset
  let B : Finset X := (I1 ∪ I2 ∪ I3).biUnion id
  have hB1 : ∀ Λ ∈ I1, Λ ⊆ B := fun Λ hΛ ↦
    Finset.subset_biUnion_of_mem id (Finset.mem_union_left _ (Finset.mem_union_left _ hΛ))
  have hB2 : ∀ Λ ∈ I2, Λ ⊆ B := fun Λ hΛ ↦
    Finset.subset_biUnion_of_mem id (Finset.mem_union_left _ (Finset.mem_union_right _ hΛ))
  have hB3 : ∀ Λ ∈ I3, Λ ⊆ B := fun Λ hΛ ↦
    Finset.subset_biUnion_of_mem id (Finset.mem_union_right _ hΛ)
  simp only [uniformDiff_mk, uniformDiffFun_eq_withCutoff hD s₀ hk hfk]
  rw [uniformDiffWithCutoff_eq_sub_restrict hD s₀ hk hfk η η'' h3 B hB3,
    uniformDiffWithCutoff_eq_sub_restrict hD s₀ hk hfk η η' h1 B hB1,
    uniformDiffWithCutoff_eq_sub_restrict hD s₀ hk hfk η' η'' h2 B hB2]
  ring

end UniformDifference

end Papers.arxiv_2408_12886
