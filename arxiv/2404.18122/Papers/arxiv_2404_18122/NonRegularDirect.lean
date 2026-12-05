module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ashley Clayton, Catherine Reilly, and Nik Ruškuc, "A characterisation of semigroups with only
countably many subdirect products with Z", arXiv:2404.18122 (v1, 2024-04-28),
https://arxiv.org/abs/2404.18122. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.GroupTheory.Semigroup.FiniteStructure
public import PaperLib.GroupTheory.Semigroup.Subdirect

/-!
# Subdirect Products of $\mathbb{Z}$ with Finite Non-Regular Semigroups

Formalizes Section `\label{sec:notreg}` of Ashley Clayton, Catherine Reilly, and Nik Ruškuc,
"A characterisation of semigroups with only countably many subdirect products with $\mathbb{Z}$"
(`arXiv:2404.18122v1`): for every finite non-regular semigroup $S$, the direct product
$\mathbb{Z} \times S$ contains uncountably many pairwise non-isomorphic subdirect products.

## Main declarations

- `Papers.arxiv_2404_18122.exists_minimal_nonregular_greenJPoset`,
  `Papers.arxiv_2404_18122.lowerIdeal`, `Papers.arxiv_2404_18122.classSet`,
  `Papers.arxiv_2404_18122.upperCompl`, `Papers.arxiv_2404_18122.isTwoSidedIdeal_lowerIdeal`,
  `Papers.arxiv_2404_18122.classSet_nonempty`,
  `Papers.arxiv_2404_18122.kernelIdeal_subset_lowerIdeal`,
  `Papers.arxiv_2404_18122.lowerIdeal_nonempty`,
  `Papers.arxiv_2404_18122.isVonNeumannRegularElem_of_mem_lowerIdeal`,
  `Papers.arxiv_2404_18122.not_isVonNeumannRegularElem_of_mem_classSet`,
  `Papers.arxiv_2404_18122.mul_mem_lowerIdeal_of_mem_classSet`: minimal non-regular
  $\mathcal{J}$-class decomposition $S = L \,\dot{\cup}\, K \,\dot{\cup}\, I$.
- `Papers.arxiv_2404_18122.subdirectPM`, `Papers.arxiv_2404_18122.mem_subdirectPM_iff`,
  `Papers.arxiv_2404_18122.zero_mem_subdirectPM`,
  `Papers.arxiv_2404_18122.isSubdirectProduct_subdirectPM`: construction and subdirectness of
  $P_M = (\{0\} \times L) \cup (M \times K) \cup (\mathbb{Z} \times I)$.
- `Papers.arxiv_2404_18122.greenJ_subdirectPM_iff`: characterization of Green's $\mathcal{J}$
  relation on $P_M$.
- `Papers.arxiv_2404_18122.mulEquiv_subdirectPM_zero_layer`,
  `Papers.arxiv_2404_18122.mulEquiv_subdirectPM_ideal_layer`,
  `Papers.arxiv_2404_18122.mulEquiv_subdirectPM_posK_layer`,
  `Papers.arxiv_2404_18122.mulEquiv_subdirectPM_ideal_fst`,
  `Papers.arxiv_2404_18122.mulEquiv_subdirectPM_K_fst`,
  `Papers.arxiv_2404_18122.eq_of_mulEquiv_subdirectPM`: rigidity of multiplicative isomorphisms
  $P_{M_1} \simeq^* P_{M_2}$ forcing $M_1 = M_2$.
- `not_countable_quotient_isoSetoidOn_isSubdirectProduct_of_not_isRegular`,
  `not_countable_setOf_isSubdirectProduct_of_not_isRegular`:
  uncountability of subdirect products (up to isomorphism) in $\mathbb{Z} \times S$ for finite
  non-regular $S$.
- `isSubdirectProduct_subdirectPM_finMonogenic_two_one`,
  `not_mulEquiv_subdirectPM_finMonogenic_two_one`,
  `not_countable_quotient_isoSetoidOn_isSubdirectProduct_finMonogenic_two_one`,
  `isVonNeumannRegularElem_of_mem_lowerIdeal_finMonogenic_two_one`,
  `mul_mem_lowerIdeal_finMonogenic_two_one`,
  `lowerIdeal_nonempty_finMonogenic_two_one`:
  concrete `[Nontrivial]` witnesses on `Semigroup.FinMonogenic 2 1`.

## Source correspondence

- `main.tex` (`arXiv:2404.18122v1`), `\label{sec:notreg}`:
  - Minimal non-regular $\mathcal{J}$-class decomposition:
    `exists_minimal_nonregular_greenJPoset`, `lowerIdeal`, `classSet`, `upperCompl`,
    `lowerIdeal_nonempty`, `isTwoSidedIdeal_lowerIdeal`, `mul_mem_lowerIdeal_of_mem_classSet`.
  - Family $P_M$ and subdirectness item `(1)`:
    `subdirectPM`, `mem_subdirectPM_iff`, `zero_mem_subdirectPM`, `isSubdirectProduct_subdirectPM`.
  - Claim `\label{cl:JPM}`: `greenJ_subdirectPM_iff`.
  - Claim `\label{cl:phioxS}`: `mulEquiv_subdirectPM_zero_layer`.
  - Claim `\label{cl:phiZxI}`: `mulEquiv_subdirectPM_ideal_layer`.
  - Claim `\label{cl:phiMK}`: `mulEquiv_subdirectPM_posK_layer`.
  - Claim `\label{cl:phike}`: `mulEquiv_subdirectPM_ideal_fst`.
  - Claim `\label{cl:phimx}`: `mulEquiv_subdirectPM_K_fst` (deducing $\epsilon = 1$ for $m > 0$ via
    `mulEquiv_subdirectPM_posK_layer` and `hM₂_nonneg`, and handling $m = 0$ via
    `mulEquiv_subdirectPM_zero_layer`).
  - Rigidity item `(2)`: `eq_of_mulEquiv_subdirectPM`.
  - Proposition `\label{pro:nonreg}`:
    `not_countable_quotient_isoSetoidOn_isSubdirectProduct_of_not_isRegular`,
    `not_countable_setOf_isSubdirectProduct_of_not_isRegular`.
-/

@[expose] public section

namespace Papers.arxiv_2404_18122

/-! ### 1. Minimal Non-Regular $\mathcal{J}$-Class Decomposition -/

section MinimalNonregularDecomposition

/-- In any finite non-regular semigroup $S$, there exists a minimal non-regular $\mathcal{J}$-class
`K₀ : Semigroup.GreenJPoset S` such that every element in `K₀` is not von Neumann regular and every
element in any strictly smaller $\mathcal{J}$-class `J < K₀` is von Neumann regular. -/
theorem exists_minimal_nonregular_greenJPoset {S : Type*} [Semigroup S] [Finite S]
    (hnonreg : ¬ Semigroup.IsRegular S) :
    ∃ K₀ : Semigroup.GreenJPoset S,
      (∀ x : S, Semigroup.GreenJPoset.mk x = K₀ → ¬ IsVonNeumannRegularElem x) ∧
      (∀ J : Semigroup.GreenJPoset S, J < K₀ →
        ∀ x : S, Semigroup.GreenJPoset.mk x = J → IsVonNeumannRegularElem x) := by
  have hex : ∃ x : S, ¬ IsVonNeumannRegularElem x := by
    rw [Semigroup.isRegular_iff] at hnonreg
    push Not at hnonreg
    exact hnonreg
  obtain ⟨x₀, hx₀⟩ := hex
  let nonregClasses : Set (Semigroup.GreenJPoset S) :=
    {J : Semigroup.GreenJPoset S | ∃ x : S, Semigroup.GreenJPoset.mk x = J ∧
      ¬ IsVonNeumannRegularElem x}
  have hfin : nonregClasses.Finite := Set.toFinite nonregClasses
  have hne : nonregClasses.Nonempty := ⟨Semigroup.GreenJPoset.mk x₀, x₀, rfl, hx₀⟩
  obtain ⟨K₀, hK₀_mem, hK₀_min⟩ := hfin.exists_minimal hne
  refine ⟨K₀, ?_, ?_⟩
  · rintro x rfl
    obtain ⟨y, hy_mk, hy_not⟩ := hK₀_mem
    have hJ : Semigroup.GreenJ x y :=
      Semigroup.GreenJPoset.mk_eq_mk_iff.mp hy_mk.symm
    exact fun hx_reg ↦
      hy_not ((Semigroup.isVonNeumannRegularElem_iff_of_greenJ_of_finite hJ).mp hx_reg)
  · intro J hJK x hxJ
    by_contra hx_not
    have hJ_mem : J ∈ nonregClasses := ⟨x, hxJ, hx_not⟩
    exact absurd hJK (not_lt_of_ge (hK₀_min hJ_mem hJK.le))

/-- Lower ideal $I = \{x \in S \mid J_x < K_0\}$ strictly below a $\mathcal{J}$-class $K_0$. -/
def lowerIdeal {S : Type*} [Semigroup S] (K₀ : Semigroup.GreenJPoset S) : Set S :=
  {x : S | Semigroup.GreenJPoset.mk x < K₀}

/-- Definitional unfolding of `Papers.arxiv_2404_18122.lowerIdeal`. -/
lemma lowerIdeal_def {S : Type*} [Semigroup S] (K₀ : Semigroup.GreenJPoset S) :
    lowerIdeal K₀ = {x : S | Semigroup.GreenJPoset.mk x < K₀} := rfl

/-- Membership characterization for `Papers.arxiv_2404_18122.lowerIdeal`. -/
@[simp, grind =]
theorem mem_lowerIdeal_iff {S : Type*} [Semigroup S] {K₀ : Semigroup.GreenJPoset S} {x : S} :
    x ∈ lowerIdeal K₀ ↔ Semigroup.GreenJPoset.mk x < K₀ := Iff.rfl

/-- Class set $K = \{x \in S \mid J_x = K_0\}$ corresponding to a $\mathcal{J}$-class $K_0$. -/
def classSet {S : Type*} [Semigroup S] (K₀ : Semigroup.GreenJPoset S) : Set S :=
  {x : S | Semigroup.GreenJPoset.mk x = K₀}

/-- Definitional unfolding of `Papers.arxiv_2404_18122.classSet`. -/
lemma classSet_def {S : Type*} [Semigroup S] (K₀ : Semigroup.GreenJPoset S) :
    classSet K₀ = {x : S | Semigroup.GreenJPoset.mk x = K₀} := rfl

/-- Membership characterization for `Papers.arxiv_2404_18122.classSet`. -/
@[simp, grind =]
theorem mem_classSet_iff {S : Type*} [Semigroup S] {K₀ : Semigroup.GreenJPoset S} {x : S} :
    x ∈ classSet K₀ ↔ Semigroup.GreenJPoset.mk x = K₀ := Iff.rfl

/-- Upper complement $L = S \setminus (I \cup K)$ above or incomparable to $K_0$. -/
def upperCompl {S : Type*} [Semigroup S] (K₀ : Semigroup.GreenJPoset S) : Set S :=
  (lowerIdeal K₀ ∪ classSet K₀)ᶜ

/-- Definitional unfolding of `Papers.arxiv_2404_18122.upperCompl`. -/
lemma upperCompl_def {S : Type*} [Semigroup S] (K₀ : Semigroup.GreenJPoset S) :
    upperCompl K₀ = (lowerIdeal K₀ ∪ classSet K₀)ᶜ := rfl

/-- Membership characterization for `Papers.arxiv_2404_18122.upperCompl`. -/
@[simp, grind =]
theorem mem_upperCompl_iff {S : Type*} [Semigroup S] {K₀ : Semigroup.GreenJPoset S} {x : S} :
    x ∈ upperCompl K₀ ↔ ¬ (Semigroup.GreenJPoset.mk x ≤ K₀) := by
  rw [upperCompl_def, Set.mem_compl_iff, Set.mem_union, mem_lowerIdeal_iff, mem_classSet_iff,
    ← le_iff_lt_or_eq]

/-- Equivalent membership characterization of `upperCompl` by exclusion from `lowerIdeal` and
`classSet`. -/
theorem mem_upperCompl_iff_not_mem {S : Type*} [Semigroup S]
    {K₀ : Semigroup.GreenJPoset S} {x : S} :
    x ∈ upperCompl K₀ ↔ x ∉ lowerIdeal K₀ ∧ x ∉ classSet K₀ := by
  rw [upperCompl_def, Set.mem_compl_iff, Set.mem_union, not_or]

/-- `lowerIdeal K₀` is a two-sided ideal of `S` for any `K₀ : Semigroup.GreenJPoset S`. -/
theorem isTwoSidedIdeal_lowerIdeal {S : Type*} [Semigroup S] (K₀ : Semigroup.GreenJPoset S) :
    Semigroup.IsTwoSidedIdeal (lowerIdeal K₀) := by
  rw [Semigroup.isTwoSidedIdeal_iff]
  refine ⟨fun s x hx ↦ ?_, fun x s hx ↦ ?_⟩
  · rw [mem_lowerIdeal_iff] at hx ⊢
    exact lt_of_le_of_lt (Semigroup.GreenJPoset.mk_mul_left_le s x) hx
  · rw [mem_lowerIdeal_iff] at hx ⊢
    exact lt_of_le_of_lt (Semigroup.GreenJPoset.mk_mul_right_le x s) hx

/-- `classSet K₀` is always nonempty. -/
theorem classSet_nonempty {S : Type*} [Semigroup S] (K₀ : Semigroup.GreenJPoset S) :
    (classSet K₀).Nonempty := by
  obtain ⟨x, hx⟩ := Semigroup.GreenJPoset.mk_surjective K₀
  exact ⟨x, mem_classSet_iff.mpr hx⟩

/-- When `classSet K₀` contains only non-regular elements of a finite semigroup `S`, the minimal
two-sided ideal `Semigroup.kernelIdeal S` is contained in `lowerIdeal K₀`. -/
theorem kernelIdeal_subset_lowerIdeal {S : Type*} [Semigroup S] [Finite S]
    {K₀ : Semigroup.GreenJPoset S}
    (hK : ∀ x ∈ classSet K₀, ¬ IsVonNeumannRegularElem x) :
    Semigroup.kernelIdeal S ⊆ lowerIdeal K₀ := fun x hx ↦ by
  have hx_reg : IsVonNeumannRegularElem x :=
    Semigroup.isVonNeumannRegularElem_of_mem_kernelIdeal hx
  have hx_le : Semigroup.GreenJPoset.mk x ≤ K₀ :=
    (Semigroup.mem_kernelIdeal_iff.mp hx).2 trivial
  refine mem_lowerIdeal_iff.mpr (lt_of_le_of_ne hx_le fun heq ↦ ?_)
  exact hK x (mem_classSet_iff.mpr heq) hx_reg

/-- When `classSet K₀` contains only non-regular elements of a finite semigroup `S`,
`lowerIdeal K₀` is nonempty. -/
theorem lowerIdeal_nonempty {S : Type*} [Semigroup S] [Finite S]
    {K₀ : Semigroup.GreenJPoset S}
    (hK : ∀ x ∈ classSet K₀, ¬ IsVonNeumannRegularElem x) :
    (lowerIdeal K₀).Nonempty := by
  have hneS : Nonempty S := ⟨(classSet_nonempty K₀).some⟩
  obtain ⟨x, hx⟩ := Semigroup.kernelIdeal_nonempty (S := S)
  exact ⟨x, kernelIdeal_subset_lowerIdeal hK hx⟩

/-- Every element of `lowerIdeal K₀` is von Neumann regular when all classes strictly below `K₀`
are regular. -/
theorem isVonNeumannRegularElem_of_mem_lowerIdeal {S : Type*} [Semigroup S]
    {K₀ : Semigroup.GreenJPoset S}
    (hmin : ∀ J : Semigroup.GreenJPoset S, J < K₀ →
      ∀ x : S, Semigroup.GreenJPoset.mk x = J → IsVonNeumannRegularElem x)
    {x : S} (hx : x ∈ lowerIdeal K₀) : IsVonNeumannRegularElem x :=
  hmin (Semigroup.GreenJPoset.mk x) (mem_lowerIdeal_iff.mp hx) x rfl

/-- Every element of `classSet K₀` is non-regular when `K₀` consists of non-regular elements. -/
theorem not_isVonNeumannRegularElem_of_mem_classSet {S : Type*} [Semigroup S]
    {K₀ : Semigroup.GreenJPoset S}
    (hK : ∀ x : S, Semigroup.GreenJPoset.mk x = K₀ → ¬ IsVonNeumannRegularElem x)
    {x : S} (hx : x ∈ classSet K₀) : ¬ IsVonNeumannRegularElem x :=
  hK x (mem_classSet_iff.mp hx)

/-- By `(J5)`, multiplying any two elements of a non-regular $\mathcal{J}$-class `classSet K₀`
in a finite semigroup lands in `lowerIdeal K₀`. -/
theorem mul_mem_lowerIdeal_of_mem_classSet {S : Type*} [Semigroup S] [Finite S]
    {K₀ : Semigroup.GreenJPoset S}
    (hK : ∀ x ∈ classSet K₀, ¬ IsVonNeumannRegularElem x)
    {k₁ k₂ : S} (hk₁ : k₁ ∈ classSet K₀) (hk₂ : k₂ ∈ classSet K₀) :
    k₁ * k₂ ∈ lowerIdeal K₀ := by
  rw [mem_lowerIdeal_iff]
  have hJ : Semigroup.GreenJ k₁ k₂ :=
    Semigroup.GreenJPoset.mk_eq_mk_iff.mp
      ((mem_classSet_iff.mp hk₁).trans (mem_classSet_iff.mp hk₂).symm)
  have hlt := Semigroup.greenJPoset_mul_lt_of_not_isVonNeumannRegularElem (hK k₁ hk₁) hJ
  rwa [mem_classSet_iff.mp hk₁] at hlt

end MinimalNonregularDecomposition

/-! ### 2. The Subsemigroup Family `P_M` and Subdirectness -/

section SubdirectPM

/-- For $M \subseteq \mathbb{N}_0$ with $0 \in M$ and a non-regular $\mathcal{J}$-class
decomposition $S = L \,\dot{\cup}\, K \,\dot{\cup}\, I$ at $K_0$, the subsemigroup
$P_M = (\{0\} \times L) \cup (M \times K) \cup (\mathbb{Z} \times I) \le \mathbb{Z} \times S$. -/
def subdirectPM {S : Type*} [Semigroup S] (K₀ : Semigroup.GreenJPoset S)
    (hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀))
    (hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀)
    (M : Set ℤ) (hM_zero : (0 : ℤ) ∈ M) :
    Subsemigroup (Multiplicative ℤ × S) where
  carrier :=
    {p : Multiplicative ℤ × S |
      (p.1 = 1 ∧ p.2 ∈ upperCompl K₀) ∨
      (Multiplicative.toAdd p.1 ∈ M ∧ p.2 ∈ classSet K₀) ∨
      p.2 ∈ lowerIdeal K₀}
  mul_mem' := by
    intro p₁ p₂ hp₁ hp₂
    have hzero : ∀ x : S,
        (1 = (1 : Multiplicative ℤ) ∧ x ∈ upperCompl K₀) ∨
        (Multiplicative.toAdd (1 : Multiplicative ℤ) ∈ M ∧ x ∈ classSet K₀) ∨
        x ∈ lowerIdeal K₀ := fun x ↦ by
      by_cases hxI : x ∈ lowerIdeal K₀
      · exact Or.inr (Or.inr hxI)
      · by_cases hxK : x ∈ classSet K₀
        · exact Or.inr (Or.inl ⟨by simpa only [toAdd_one] using hM_zero, hxK⟩)
        · exact Or.inl ⟨rfl, mem_upperCompl_iff_not_mem.mpr ⟨hxI, hxK⟩⟩
    rcases hp₁ with ⟨hp₁_one, hp₁L⟩ | ⟨hp₁M, hp₁K⟩ | hp₁I
    · rcases hp₂ with ⟨hp₂_one, _⟩ | ⟨hp₂M, hp₂K⟩ | hp₂I
      · change (p₁.1 * p₂.1 = 1 ∧ p₁.2 * p₂.2 ∈ upperCompl K₀) ∨
          (Multiplicative.toAdd (p₁.1 * p₂.1) ∈ M ∧ p₁.2 * p₂.2 ∈ classSet K₀) ∨
          p₁.2 * p₂.2 ∈ lowerIdeal K₀
        rw [hp₁_one, hp₂_one, mul_one]
        exact hzero (p₁.2 * p₂.2)
      · have hle : Semigroup.GreenJPoset.mk (p₁.2 * p₂.2) ≤ K₀ :=
          (mem_classSet_iff.mp hp₂K) ▸ Semigroup.GreenJPoset.mk_mul_left_le p₁.2 p₂.2
        rcases eq_or_lt_of_le hle with heq | hlt
        · refine Or.inr (Or.inl ⟨?_, mem_classSet_iff.mpr heq⟩)
          change Multiplicative.toAdd (p₁.1 * p₂.1) ∈ M
          rwa [hp₁_one, one_mul]
        · exact Or.inr (Or.inr (mem_lowerIdeal_iff.mpr hlt))
      · exact Or.inr (Or.inr (hI.mul_left p₁.2 hp₂I))
    · rcases hp₂ with ⟨hp₂_one, _⟩ | ⟨_, hp₂K⟩ | hp₂I
      · have hle : Semigroup.GreenJPoset.mk (p₁.2 * p₂.2) ≤ K₀ :=
          (mem_classSet_iff.mp hp₁K) ▸ Semigroup.GreenJPoset.mk_mul_right_le p₁.2 p₂.2
        rcases eq_or_lt_of_le hle with heq | hlt
        · refine Or.inr (Or.inl ⟨?_, mem_classSet_iff.mpr heq⟩)
          change Multiplicative.toAdd (p₁.1 * p₂.1) ∈ M
          rwa [hp₂_one, mul_one]
        · exact Or.inr (Or.inr (mem_lowerIdeal_iff.mpr hlt))
      · exact Or.inr (Or.inr (hK p₁.2 hp₁K p₂.2 hp₂K))
      · exact Or.inr (Or.inr (hI.mul_left p₁.2 hp₂I))
    · exact Or.inr (Or.inr (hI.mul_right hp₁I p₂.2))

/-- Membership characterization for `Papers.arxiv_2404_18122.subdirectPM`. -/
@[simp, grind =]
theorem mem_subdirectPM_iff {S : Type*} [Semigroup S] (K₀ : Semigroup.GreenJPoset S)
    (hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀))
    (hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀)
    (M : Set ℤ) (hM_zero : (0 : ℤ) ∈ M) {p : Multiplicative ℤ × S} :
    p ∈ subdirectPM K₀ hI hK M hM_zero ↔
      (p.1 = 1 ∧ p.2 ∈ upperCompl K₀) ∨
      (Multiplicative.toAdd p.1 ∈ M ∧ p.2 ∈ classSet K₀) ∨
      p.2 ∈ lowerIdeal K₀ := Iff.rfl

/-- Every pair `(1, x)` with zero first coordinate belongs to `subdirectPM`. -/
theorem zero_mem_subdirectPM {S : Type*} [Semigroup S] (K₀ : Semigroup.GreenJPoset S)
    (hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀))
    (hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀)
    (M : Set ℤ) (hM_zero : (0 : ℤ) ∈ M) (x : S) :
    (1, x) ∈ subdirectPM K₀ hI hK M hM_zero := by
  rw [mem_subdirectPM_iff]
  by_cases hxI : x ∈ lowerIdeal K₀
  · exact Or.inr (Or.inr hxI)
  · by_cases hxK : x ∈ classSet K₀
    · exact Or.inr (Or.inl ⟨by simpa only [toAdd_one] using hM_zero, hxK⟩)
    · exact Or.inl ⟨rfl, mem_upperCompl_iff_not_mem.mpr ⟨hxI, hxK⟩⟩

/-- **Part (1)**: Whenever `lowerIdeal K₀` is nonempty, `subdirectPM` is a subdirect product in
`Multiplicative ℤ × S`. -/
theorem isSubdirectProduct_subdirectPM {S : Type*} [Semigroup S] (K₀ : Semigroup.GreenJPoset S)
    (hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀))
    (hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀)
    (hIne : (lowerIdeal K₀).Nonempty) (M : Set ℤ) (hM_zero : (0 : ℤ) ∈ M) :
    Subsemigroup.IsSubdirectProduct (subdirectPM K₀ hI hK M hM_zero) := by
  rw [Subsemigroup.isSubdirectProduct_iff_forall_exists]
  obtain ⟨x₀, hx₀⟩ := hIne
  refine ⟨fun a ↦ ⟨x₀, (mem_subdirectPM_iff K₀ hI hK M hM_zero).mpr (Or.inr (Or.inr hx₀))⟩,
    fun x ↦ ⟨1, zero_mem_subdirectPM K₀ hI hK M hM_zero x⟩⟩

end SubdirectPM

/-! ### 3. Green's $\mathcal{J}$-Relation on `P_M` -/

section GreenJPM

private def fstWithOne {S : Type*} [Semigroup S] (P : Subsemigroup (Multiplicative ℤ × S)) :
    WithOne ↥P →* Multiplicative ℤ where
  toFun := WithOne.recOneCoe 1 fun p ↦ p.1.1
  map_one' := rfl
  map_mul' u v := by
    cases u with
    | one => cases v <;> simp
    | coe p =>
      cases v with
      | one => simp
      | coe q =>
        rw [← WithOne.coe_mul]
        rfl

private lemma fstWithOne_one {S : Type*} [Semigroup S] (P : Subsemigroup (Multiplicative ℤ × S)) :
    fstWithOne P 1 = 1 := rfl

private lemma fstWithOne_coe {S : Type*} [Semigroup S] (P : Subsemigroup (Multiplicative ℤ × S))
    (p : ↥P) : fstWithOne P (p : WithOne ↥P) = p.1.1 := rfl

private def sndWithOne {S : Type*} [Semigroup S] (P : Subsemigroup (Multiplicative ℤ × S)) :
    WithOne ↥P →* WithOne S where
  toFun := WithOne.recOneCoe 1 fun p ↦ (p.1.2 : WithOne S)
  map_one' := rfl
  map_mul' u v := by
    cases u with
    | one => cases v <;> simp
    | coe p =>
      cases v with
      | one => simp
      | coe q =>
        rw [← WithOne.coe_mul]
        exact (WithOne.coe_mul p.1.2 q.1.2).symm

private lemma sndWithOne_one {S : Type*} [Semigroup S] (P : Subsemigroup (Multiplicative ℤ × S)) :
    sndWithOne P 1 = 1 := rfl

private lemma sndWithOne_coe {S : Type*} [Semigroup S] (P : Subsemigroup (Multiplicative ℤ × S))
    (p : ↥P) : sndWithOne P (p : WithOne ↥P) = (p.1.2 : WithOne S) := rfl

private def toProdWithOne {S : Type*} [Semigroup S] (P : Subsemigroup (Multiplicative ℤ × S)) :
    WithOne ↥P →* Multiplicative ℤ × WithOne S where
  toFun u := (fstWithOne P u, sndWithOne P u)
  map_one' := rfl
  map_mul' u v := Prod.ext (map_mul (fstWithOne P) u v) (map_mul (sndWithOne P) u v)

private lemma toProdWithOne_injective {S : Type*} [Semigroup S]
    (P : Subsemigroup (Multiplicative ℤ × S)) : Function.Injective (toProdWithOne P) := by
  intro u v huv
  cases u with
  | one =>
    cases v with
    | one => rfl
    | coe q =>
      have h2 : (1 : WithOne S) = (q.1.2 : WithOne S) := (Prod.ext_iff.mp huv).2
      exact False.elim (WithOne.one_ne_coe h2)
  | coe p =>
    cases v with
    | one =>
      have h2 : (p.1.2 : WithOne S) = (1 : WithOne S) := (Prod.ext_iff.mp huv).2
      exact False.elim (WithOne.coe_ne_one h2)
    | coe q =>
      have h1 : p.1.1 = q.1.1 := (Prod.ext_iff.mp huv).1
      have h2 : p.1.2 = q.1.2 := WithOne.coe_inj.mp (Prod.ext_iff.mp huv).2
      exact congrArg WithOne.coe (Subtype.ext (Prod.ext h1 h2))

private lemma toProdWithOne_eq_iff {S : Type*} [Semigroup S]
    (P : Subsemigroup (Multiplicative ℤ × S)) (u v : WithOne ↥P) :
    toProdWithOne P u = toProdWithOne P v ↔
      fstWithOne P u = fstWithOne P v ∧ sndWithOne P u = sndWithOne P v :=
  Prod.ext_iff

private def liftZeroWithOne {S : Type*} [Semigroup S]
    {K₀ : Semigroup.GreenJPoset S} {hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀)}
    {hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀}
    {M : Set ℤ} {hM_zero : (0 : ℤ) ∈ M} :
    WithOne S →* WithOne ↥(subdirectPM K₀ hI hK M hM_zero) where
  toFun := WithOne.recOneCoe 1 fun x ↦
    (⟨(1, x), zero_mem_subdirectPM K₀ hI hK M hM_zero x⟩ :
      ↥(subdirectPM K₀ hI hK M hM_zero))
  map_one' := rfl
  map_mul' u v := by
    cases u with
    | one => cases v <;> simp
    | coe x =>
      cases v with
      | one => simp
      | coe y =>
        change (WithOne.coe (⟨(1, x * y), zero_mem_subdirectPM K₀ hI hK M hM_zero (x * y)⟩ :
            ↥(subdirectPM K₀ hI hK M hM_zero))) =
          (WithOne.coe (⟨(1, x), zero_mem_subdirectPM K₀ hI hK M hM_zero x⟩ :
            ↥(subdirectPM K₀ hI hK M hM_zero))) *
          (WithOne.coe (⟨(1, y), zero_mem_subdirectPM K₀ hI hK M hM_zero y⟩ :
            ↥(subdirectPM K₀ hI hK M hM_zero)))
        rw [← WithOne.coe_mul]
        congr 1

private lemma fstWithOne_liftZeroWithOne {S : Type*} [Semigroup S]
    {K₀ : Semigroup.GreenJPoset S} {hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀)}
    {hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀}
    {M : Set ℤ} {hM_zero : (0 : ℤ) ∈ M} (w : WithOne S) :
    fstWithOne (subdirectPM K₀ hI hK M hM_zero) (liftZeroWithOne w) = 1 := by
  cases w with
  | one => rfl
  | coe x => rfl

private lemma sndWithOne_liftZeroWithOne {S : Type*} [Semigroup S]
    {K₀ : Semigroup.GreenJPoset S} {hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀)}
    {hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀}
    {M : Set ℤ} {hM_zero : (0 : ℤ) ∈ M} (w : WithOne S) :
    sndWithOne (subdirectPM K₀ hI hK M hM_zero) (liftZeroWithOne w) = w := by
  cases w with
  | one => rfl
  | coe x => rfl

private lemma mem_lowerIdeal_fst_of_greenJLE_of_toAdd_lt {S : Type*} [Semigroup S]
    {K₀ : Semigroup.GreenJPoset S} {hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀)}
    {hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀}
    {M : Set ℤ} (hM_nonneg : ∀ m ∈ M, 0 ≤ m) {hM_zero : (0 : ℤ) ∈ M}
    {p q : ↥(subdirectPM K₀ hI hK M hM_zero)}
    (hpq : Semigroup.GreenJLE p q)
    (hlt : Multiplicative.toAdd p.1.1 < Multiplicative.toAdd q.1.1) :
    p.1.2 ∈ lowerIdeal K₀ := by
  obtain ⟨u, v, huv⟩ := hpq
  have hfst : Multiplicative.toAdd
      (fstWithOne (subdirectPM K₀ hI hK M hM_zero) u) +
      Multiplicative.toAdd q.1.1 +
      Multiplicative.toAdd (fstWithOne (subdirectPM K₀ hI hK M hM_zero) v) =
      Multiplicative.toAdd p.1.1 := by
    have h1 := congrArg (fun w ↦ Multiplicative.toAdd
      (fstWithOne (subdirectPM K₀ hI hK M hM_zero) w)) huv
    simpa only [map_mul, toAdd_mul, fstWithOne_coe] using h1
  have hneg : Multiplicative.toAdd (fstWithOne (subdirectPM K₀ hI hK M hM_zero) u) < 0 ∨
      Multiplicative.toAdd (fstWithOne (subdirectPM K₀ hI hK M hM_zero) v) < 0 := by
    omega
  have hsnd := congrArg (sndWithOne (subdirectPM K₀ hI hK M hM_zero)) huv
  simp only [map_mul, sndWithOne_coe] at hsnd
  have mem_I_of_toAdd_neg : ∀ r : ↥(subdirectPM K₀ hI hK M hM_zero),
      Multiplicative.toAdd r.1.1 < 0 → r.1.2 ∈ lowerIdeal K₀ := fun r hr ↦ by
    rcases (mem_subdirectPM_iff K₀ hI hK M hM_zero).mp r.2 with ⟨h1, _⟩ | ⟨hm, _⟩ | hI_mem
    · rw [h1, toAdd_one] at hr; omega
    · have h0 := hM_nonneg _ hm; omega
    · exact hI_mem
  rcases hneg with hu_neg | hv_neg
  · cases u with
    | one =>
      rw [fstWithOne_one, toAdd_one] at hu_neg
      omega
    | coe u₀ =>
      have hu₀I : u₀.1.2 ∈ lowerIdeal K₀ := mem_I_of_toAdd_neg u₀ hu_neg
      rw [sndWithOne_coe] at hsnd
      cases v with
      | one =>
        rw [sndWithOne_one, mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at hsnd
        exact hsnd ▸ hI.mul_right hu₀I q.1.2
      | coe v₀ =>
        rw [sndWithOne_coe, ← WithOne.coe_mul, ← WithOne.coe_mul, WithOne.coe_inj] at hsnd
        exact hsnd ▸ hI.mul_right (hI.mul_right hu₀I q.1.2) v₀.1.2
  · cases v with
    | one =>
      rw [fstWithOne_one, toAdd_one] at hv_neg
      omega
    | coe v₀ =>
      have hv₀I : v₀.1.2 ∈ lowerIdeal K₀ := mem_I_of_toAdd_neg v₀ hv_neg
      rw [sndWithOne_coe] at hsnd
      cases u with
      | one =>
        rw [sndWithOne_one, one_mul, ← WithOne.coe_mul, WithOne.coe_inj] at hsnd
        exact hsnd ▸ hI.mul_left q.1.2 hv₀I
      | coe u₀ =>
        rw [sndWithOne_coe, ← WithOne.coe_mul, ← WithOne.coe_mul, WithOne.coe_inj] at hsnd
        exact hsnd ▸ hI.mul_left (u₀.1.2 * q.1.2) hv₀I

/-- **Claim `cl:JPM`**: Characterization of Green's $\mathcal{J}$-relation on `subdirectPM`. -/
theorem greenJ_subdirectPM_iff {S : Type*} [Semigroup S] [Finite S]
    {K₀ : Semigroup.GreenJPoset S}
    {hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀)}
    {hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀}
    (hI_reg : ∀ x ∈ lowerIdeal K₀, IsVonNeumannRegularElem x)
    {M : Set ℤ} (hM_nonneg : ∀ m ∈ M, 0 ≤ m) {hM_zero : (0 : ℤ) ∈ M}
    (p q : ↥(subdirectPM K₀ hI hK M hM_zero)) :
    Semigroup.GreenJ p q ↔
      Semigroup.GreenJ p.1.2 q.1.2 ∧
        (p.1.1 = q.1.1 ∨ (p.1.2 ∈ lowerIdeal K₀ ∧ q.1.2 ∈ lowerIdeal K₀)) := by
  let P := subdirectPM K₀ hI hK M hM_zero
  let sndHom : ↥P →ₙ* S := ⟨fun r ↦ r.1.2, fun _ _ ↦ rfl⟩
  constructor
  · intro hpq
    have hJ_snd : Semigroup.GreenJ p.1.2 q.1.2 := hpq.map sndHom
    refine ⟨hJ_snd, ?_⟩
    by_cases heq : p.1.1 = q.1.1
    · exact Or.inl heq
    · refine Or.inr ?_
      have hne : Multiplicative.toAdd p.1.1 ≠ Multiplicative.toAdd q.1.1 :=
        fun h ↦ heq (Multiplicative.toAdd.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpI : p.1.2 ∈ lowerIdeal K₀ :=
          mem_lowerIdeal_fst_of_greenJLE_of_toAdd_lt hM_nonneg hpq.1 hlt
        have hqI : q.1.2 ∈ lowerIdeal K₀ := mem_lowerIdeal_iff.mpr
          (lt_of_le_of_lt (Semigroup.GreenJPoset.le_iff.mpr hJ_snd.2) (mem_lowerIdeal_iff.mp hpI))
        exact ⟨hpI, hqI⟩
      · have hqI : q.1.2 ∈ lowerIdeal K₀ :=
          mem_lowerIdeal_fst_of_greenJLE_of_toAdd_lt hM_nonneg hpq.2 hgt
        have hpI : p.1.2 ∈ lowerIdeal K₀ := mem_lowerIdeal_iff.mpr
          (lt_of_le_of_lt (Semigroup.GreenJPoset.le_iff.mpr hJ_snd.1) (mem_lowerIdeal_iff.mp hqI))
        exact ⟨hpI, hqI⟩
  · rintro ⟨hJ_snd, heq | ⟨hpI, hqI⟩⟩
    · have hle_eq : ∀ {a b : ↥P}, a.1.1 = b.1.1 → Semigroup.GreenJLE a.1.2 b.1.2 →
          Semigroup.GreenJLE a b := fun {a b} hab hJ ↦ by
        obtain ⟨u, v, huv⟩ := hJ
        refine ⟨liftZeroWithOne u, liftZeroWithOne v, toProdWithOne_injective P ?_⟩
        dsimp only [P]
        rw [toProdWithOne_eq_iff, map_mul, map_mul, map_mul, map_mul]
        refine ⟨?_, ?_⟩
        · rw [fstWithOne_liftZeroWithOne, fstWithOne_liftZeroWithOne, fstWithOne_coe,
            fstWithOne_coe, one_mul, mul_one, hab]
        · rw [sndWithOne_liftZeroWithOne, sndWithOne_liftZeroWithOne, sndWithOne_coe,
            sndWithOne_coe, huv]
      exact ⟨hle_eq heq hJ_snd.1, hle_eq heq.symm hJ_snd.2⟩
    · have hle_ideal : ∀ {a b : ↥P}, Semigroup.GreenJ a.1.2 b.1.2 → b.1.2 ∈ lowerIdeal K₀ →
          Semigroup.GreenJLE a b := fun {a b} hJ hbI ↦ by
        obtain ⟨u₁, hu₁, u₂, hu₂, hu_prod⟩ :=
          Semigroup.exists_mul_mul_eq_mem_greenJClass hJ.symm (hI_reg b.1.2 hbI)
        have hu₁I : u₁ ∈ lowerIdeal K₀ := mem_lowerIdeal_iff.mpr
          ((Semigroup.GreenJPoset.mk_eq_mk_iff.mpr
            (Semigroup.mem_greenJClass_iff.mp hu₁)) ▸ mem_lowerIdeal_iff.mp hbI)
        have hu₂I : u₂ ∈ lowerIdeal K₀ := mem_lowerIdeal_iff.mpr
          ((Semigroup.GreenJPoset.mk_eq_mk_iff.mpr
            (Semigroup.mem_greenJClass_iff.mp hu₂)) ▸ mem_lowerIdeal_iff.mp hbI)
        let w₁ : ↥P := ⟨(a.1.1 * b.1.1⁻¹, u₁),
          (mem_subdirectPM_iff K₀ hI hK M hM_zero).mpr (Or.inr (Or.inr hu₁I))⟩
        let w₂ : ↥P := ⟨(1, u₂),
          (mem_subdirectPM_iff K₀ hI hK M hM_zero).mpr (Or.inr (Or.inr hu₂I))⟩
        refine ⟨w₁, w₂, ?_⟩
        rw [← WithOne.coe_mul, ← WithOne.coe_mul, WithOne.coe_inj]
        apply Subtype.ext
        exact Prod.ext
          (by change a.1.1 * b.1.1⁻¹ * b.1.1 * 1 = a.1.1; rw [mul_one, inv_mul_cancel_right])
          hu_prod
      exact ⟨hle_ideal hJ_snd hqI, hle_ideal hJ_snd.symm hpI⟩

end GreenJPM

/-! ### 4. Isomorphism Rigidity Claims (`cl:phioxS` through `cl:phimx`) -/

section RigidityClaims

private lemma finite_closure_singleton_iff_fst_eq_one {S : Type*} [Semigroup S] [Finite S]
    (P : Subsemigroup (Multiplicative ℤ × S)) (p : ↥P) :
    Finite ↥(Subsemigroup.closure ({p} : Set ↥P)) ↔ p.1.1 = 1 := by
  have hppow_fst : ∀ n : ℕ+, (Semigroup.ppow p n).1.1 = p.1.1 ^ (n : ℕ) := fun n ↦ by
    induction n using PNat.recOn with
    | one => rw [Semigroup.ppow_one, PNat.one_coe, pow_one]
    | succ k ih =>
      rw [Semigroup.ppow_succ, PNat.add_coe, PNat.one_coe, pow_succ]
      change (Semigroup.ppow p k).1.1 * p.1.1 = p.1.1 ^ (k : ℕ) * p.1.1
      rw [ih]
  constructor
  · intro hfin
    by_contra hne
    have hadd_ne : Multiplicative.toAdd p.1.1 ≠ 0 :=
      fun h ↦ hne (Multiplicative.toAdd.injective h)
    have hinj : Function.Injective (Semigroup.ppow p) := fun m n hmn ↦ by
      have hfst : p.1.1 ^ (m : ℕ) = p.1.1 ^ (n : ℕ) := by
        simpa only [hppow_fst] using congrArg (fun r : ↥P ↦ r.1.1) hmn
      have hmul := congrArg Multiplicative.toAdd hfst
      simp only [toAdd_pow] at hmul
      have hmn_nat : (m : ℕ) = (n : ℕ) := by
        have hmul_int : ((m : ℕ) : ℤ) * Multiplicative.toAdd p.1.1 =
            ((n : ℕ) : ℤ) * Multiplicative.toAdd p.1.1 := hmul
        exact Int.ofNat.inj (mul_right_cancel₀ hadd_ne hmul_int)
      exact PNat.eq hmn_nat
    have hinf : Infinite ↥(Subsemigroup.closure ({p} : Set ↥P)) :=
      Semigroup.infinite_closure_singleton_iff_injective_ppow.mpr hinj
    exact not_finite ↥(Subsemigroup.closure ({p} : Set ↥P))
  · intro hp1
    refine Finite.of_injective
      (fun q : ↥(Subsemigroup.closure ({p} : Set ↥P)) ↦ (q : ↥P).1.2) fun q₁ q₂ hq ↦ ?_
    obtain ⟨n₁, hn₁⟩ := Semigroup.mem_closure_singleton_iff_exists_ppow.mp q₁.2
    obtain ⟨n₂, hn₂⟩ := Semigroup.mem_closure_singleton_iff_exists_ppow.mp q₂.2
    have h1 : (q₁ : ↥P).1.1 = 1 := by
      rw [← hn₁, hppow_fst, hp1, one_pow]
    have h2 : (q₂ : ↥P).1.1 = 1 := by
      rw [← hn₂, hppow_fst, hp1, one_pow]
    exact Subtype.ext (Subtype.ext (Prod.ext (h1.trans h2.symm) hq))

/-- **Claim `cl:phioxS`**: Any multiplicative isomorphism `P_{M₁} ≃* P_{M₂}` preserves the
zero-first-coordinate layer `{0} × S`. -/
theorem mulEquiv_subdirectPM_zero_layer {S : Type*} [Semigroup S] [Finite S]
    {K₀ : Semigroup.GreenJPoset S}
    {hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀)}
    {hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀}
    {M₁ M₂ : Set ℤ} {hM₁_zero : (0 : ℤ) ∈ M₁} {hM₂_zero : (0 : ℤ) ∈ M₂}
    (φ : ↥(subdirectPM K₀ hI hK M₁ hM₁_zero) ≃* ↥(subdirectPM K₀ hI hK M₂ hM₂_zero))
    (p : ↥(subdirectPM K₀ hI hK M₁ hM₁_zero)) :
    (φ p).1.1 = 1 ↔ p.1.1 = 1 := by
  rw [← finite_closure_singleton_iff_fst_eq_one, ← finite_closure_singleton_iff_fst_eq_one]
  have hmap : (Subsemigroup.closure ({p} : Set _)).map (φ : _ →ₙ* _) =
      Subsemigroup.closure ({φ p} : Set _) := by
    apply le_antisymm
    · exact Subsemigroup.map_le_iff_le_comap.mpr (Subsemigroup.closure_le.mpr
        (Set.singleton_subset_iff.mpr (Subsemigroup.subset_closure rfl)))
    · refine Subsemigroup.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
      exact Subsemigroup.mem_map_of_mem _ (Subsemigroup.subset_closure rfl)
  have hequiv : ↥(Subsemigroup.closure ({p} : Set _)) ≃*
      ↥(Subsemigroup.closure ({φ p} : Set _)) :=
    (Subsemigroup.equivMapOfInjective (Subsemigroup.closure ({p} : Set _))
      (φ : _ →ₙ* _) φ.injective).trans (MulEquiv.subsemigroupCongr hmap)
  exact hequiv.symm.toEquiv.finite_iff

private lemma infinite_greenJClass_iff_mem_lowerIdeal {S : Type*} [Semigroup S] [Finite S]
    {K₀ : Semigroup.GreenJPoset S}
    {hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀)}
    {hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀}
    (hI_reg : ∀ x ∈ lowerIdeal K₀, IsVonNeumannRegularElem x)
    {M : Set ℤ} (hM_nonneg : ∀ m ∈ M, 0 ≤ m) {hM_zero : (0 : ℤ) ∈ M}
    (p : ↥(subdirectPM K₀ hI hK M hM_zero)) :
    Infinite (Semigroup.greenJClass p) ↔ p.1.2 ∈ lowerIdeal K₀ := by
  constructor
  · intro hinf
    by_contra hpI
    have hinj : Function.Injective
        (fun q : Semigroup.greenJClass p ↦ (q : ↥(subdirectPM K₀ hI hK M hM_zero)).1.2) := by
      intro q₁ q₂ hq
      have hJ₁ := (greenJ_subdirectPM_iff hI_reg hM_nonneg q₁.1 p).mp
        (Semigroup.mem_greenJClass_iff.mp q₁.2)
      have hJ₂ := (greenJ_subdirectPM_iff hI_reg hM_nonneg q₂.1 p).mp
        (Semigroup.mem_greenJClass_iff.mp q₂.2)
      have hfst₁ : q₁.1.1.1 = p.1.1 := hJ₁.2.elim id fun h ↦ (hpI h.2).elim
      have hfst₂ : q₂.1.1.1 = p.1.1 := hJ₂.2.elim id fun h ↦ (hpI h.2).elim
      exact Subtype.ext (Subtype.ext (Prod.ext (hfst₁.trans hfst₂.symm) hq))
    have hfin : Finite (Semigroup.greenJClass p) := Finite.of_injective _ hinj
    exact not_finite (Semigroup.greenJClass p)
  · intro hpI
    let f : ℤ → Semigroup.greenJClass p := fun n ↦
      ⟨⟨(Multiplicative.ofAdd n, p.1.2),
          (mem_subdirectPM_iff K₀ hI hK M hM_zero).mpr (Or.inr (Or.inr hpI))⟩,
        Semigroup.mem_greenJClass_iff.mpr ((greenJ_subdirectPM_iff hI_reg hM_nonneg _ p).mpr
          ⟨Semigroup.GreenJ.refl _, Or.inr ⟨hpI, hpI⟩⟩)⟩
    have hf : Function.Injective f := fun m n hmn ↦
      Multiplicative.ofAdd.injective (congrArg (fun r : Semigroup.greenJClass p ↦ r.1.1.1) hmn)
    exact Infinite.of_injective f hf

/-- **Claim `cl:phiZxI`**: Any multiplicative isomorphism `P_{M₁} ≃* P_{M₂}` preserves the
lower-ideal layer `ℤ × I`. -/
theorem mulEquiv_subdirectPM_ideal_layer {S : Type*} [Semigroup S] [Finite S]
    {K₀ : Semigroup.GreenJPoset S}
    {hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀)}
    {hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀}
    (hI_reg : ∀ x ∈ lowerIdeal K₀, IsVonNeumannRegularElem x)
    {M₁ M₂ : Set ℤ} (hM₁_nonneg : ∀ m ∈ M₁, 0 ≤ m) {hM₁_zero : (0 : ℤ) ∈ M₁}
    (hM₂_nonneg : ∀ m ∈ M₂, 0 ≤ m) {hM₂_zero : (0 : ℤ) ∈ M₂}
    (φ : ↥(subdirectPM K₀ hI hK M₁ hM₁_zero) ≃* ↥(subdirectPM K₀ hI hK M₂ hM₂_zero))
    (p : ↥(subdirectPM K₀ hI hK M₁ hM₁_zero)) :
    (φ p).1.2 ∈ lowerIdeal K₀ ↔ p.1.2 ∈ lowerIdeal K₀ := by
  rw [← infinite_greenJClass_iff_mem_lowerIdeal hI_reg hM₂_nonneg,
    ← infinite_greenJClass_iff_mem_lowerIdeal hI_reg hM₁_nonneg]
  let e : Semigroup.greenJClass p ≃ Semigroup.greenJClass (φ p) :=
    { toFun := fun q ↦
        ⟨φ q.1, Semigroup.mem_greenJClass_iff.mpr
          (φ.greenJ_iff.mpr (Semigroup.mem_greenJClass_iff.mp q.2))⟩
      invFun := fun q ↦ ⟨φ.symm q.1, Semigroup.mem_greenJClass_iff.mpr (by
        have hJ := Semigroup.mem_greenJClass_iff.mp q.2
        rw [← φ.apply_symm_apply q.1] at hJ
        exact φ.greenJ_iff.mp hJ)⟩
      left_inv := fun q ↦ Subtype.ext (φ.symm_apply_apply q.1)
      right_inv := fun q ↦ Subtype.ext (φ.apply_symm_apply q.1) }
  exact e.symm.infinite_iff

private lemma toAdd_mem_sdiff_zero_and_classSet_iff {S : Type*} [Semigroup S]
    {K₀ : Semigroup.GreenJPoset S} {hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀)}
    {hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀}
    {M : Set ℤ} {hM_zero : (0 : ℤ) ∈ M}
    (p : ↥(subdirectPM K₀ hI hK M hM_zero)) :
    (Multiplicative.toAdd p.1.1 ∈ M \ {0} ∧ p.1.2 ∈ classSet K₀) ↔
      p.1.1 ≠ 1 ∧ p.1.2 ∉ lowerIdeal K₀ := by
  constructor
  · rintro ⟨⟨_, hm0⟩, hpK⟩
    refine ⟨fun h1 ↦ hm0 (by rw [h1, toAdd_one]; rfl), fun hpI ↦ ?_⟩
    exact ne_of_lt (mem_lowerIdeal_iff.mp hpI) (mem_classSet_iff.mp hpK)
  · rintro ⟨hp1, hpI⟩
    rcases (mem_subdirectPM_iff K₀ hI hK M hM_zero).mp p.2 with
      ⟨h1, _⟩ | ⟨hm, hpK⟩ | hI_mem
    · exact (hp1 h1).elim
    · refine ⟨⟨hm, fun hm0 ↦ hp1 ?_⟩, hpK⟩
      rw [Set.mem_singleton_iff] at hm0
      exact Multiplicative.toAdd.injective (by rw [hm0, toAdd_one])
    · exact (hpI hI_mem).elim

/-- **Claim `cl:phiMK`**: Any multiplicative isomorphism `P_{M₁} ≃* P_{M₂}` maps
`(M₁ \ {0}) × K` onto `(M₂ \ {0}) × K`. -/
theorem mulEquiv_subdirectPM_posK_layer {S : Type*} [Semigroup S] [Finite S]
    {K₀ : Semigroup.GreenJPoset S}
    {hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀)}
    {hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀}
    (hI_reg : ∀ x ∈ lowerIdeal K₀, IsVonNeumannRegularElem x)
    {M₁ M₂ : Set ℤ} (hM₁_nonneg : ∀ m ∈ M₁, 0 ≤ m) {hM₁_zero : (0 : ℤ) ∈ M₁}
    (hM₂_nonneg : ∀ m ∈ M₂, 0 ≤ m) {hM₂_zero : (0 : ℤ) ∈ M₂}
    (φ : ↥(subdirectPM K₀ hI hK M₁ hM₁_zero) ≃* ↥(subdirectPM K₀ hI hK M₂ hM₂_zero))
    (p : ↥(subdirectPM K₀ hI hK M₁ hM₁_zero)) :
    (Multiplicative.toAdd (φ p).1.1 ∈ M₂ \ {0} ∧ (φ p).1.2 ∈ classSet K₀) ↔
      (Multiplicative.toAdd p.1.1 ∈ M₁ \ {0} ∧ p.1.2 ∈ classSet K₀) := by
  simp only [toAdd_mem_sdiff_zero_and_classSet_iff, ne_eq,
    mulEquiv_subdirectPM_zero_layer φ p,
    mulEquiv_subdirectPM_ideal_layer hI_reg hM₁_nonneg hM₂_nonneg φ p]

private lemma mem_lowerIdeal_of_mem_greenJClass {S : Type*} [Semigroup S]
    {K₀ : Semigroup.GreenJPoset S} {x y : S} (hx : x ∈ lowerIdeal K₀)
    (hy : y ∈ Semigroup.greenJClass x) : y ∈ lowerIdeal K₀ :=
  mem_lowerIdeal_iff.mpr
    ((Semigroup.GreenJPoset.mk_eq_mk_iff.mpr (Semigroup.mem_greenJClass_iff.mp hy)) ▸
      mem_lowerIdeal_iff.mp hx)

private lemma ideal_dir_formula {S : Type*} [Semigroup S] [Finite S]
    {K₀ : Semigroup.GreenJPoset S}
    {hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀)}
    {hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀}
    (hI_reg : ∀ x ∈ lowerIdeal K₀, IsVonNeumannRegularElem x)
    {M₁ M₂ : Set ℤ} {hM₁_zero : (0 : ℤ) ∈ M₁} {hM₂_zero : (0 : ℤ) ∈ M₂}
    (φ : ↥(subdirectPM K₀ hI hK M₁ hM₁_zero) ≃* ↥(subdirectPM K₀ hI hK M₂ hM₂_zero))
    {e : S} (he_idem : IsIdempotentElem e) (heI : e ∈ lowerIdeal K₀) (dir : ℤ)
    {y : S} (hy : y ∈ Semigroup.greenJClass e) (n : ℕ+) :
    Multiplicative.toAdd (φ ⟨(Multiplicative.ofAdd ((n : ℕ) * dir), y),
      (mem_subdirectPM_iff K₀ hI hK M₁ hM₁_zero).mpr
        (Or.inr (Or.inr (mem_lowerIdeal_of_mem_greenJClass heI hy)))⟩).1.1 =
      (n : ℕ) * Multiplicative.toAdd (φ ⟨(Multiplicative.ofAdd dir, e),
        (mem_subdirectPM_iff K₀ hI hK M₁ hM₁_zero).mpr (Or.inr (Or.inr heI))⟩).1.1 := by
  let P₁ := subdirectPM K₀ hI hK M₁ hM₁_zero
  let P₂ := subdirectPM K₀ hI hK M₂ hM₂_zero
  let mk₁ : ∀ k : ℤ, ∀ z ∈ lowerIdeal K₀, ↥P₁ := fun k z hz ↦
    ⟨(Multiplicative.ofAdd k, z),
      (mem_subdirectPM_iff K₀ hI hK M₁ hM₁_zero).mpr (Or.inr (Or.inr hz))⟩
  let e_dir : ↥P₁ := mk₁ dir e heI
  have hppow : ∀ m : ℕ+, Semigroup.ppow e_dir m = mk₁ ((m : ℕ) * dir) e heI := fun m ↦ by
    induction m using PNat.recOn with
    | one => rw [Semigroup.ppow_one, PNat.one_coe, Nat.cast_one, one_mul]
    | succ r ih =>
      rw [Semigroup.ppow_succ, ih]
      apply Subtype.ext
      apply Prod.ext
      · change Multiplicative.ofAdd (((r : ℕ) : ℤ) * dir) * Multiplicative.ofAdd dir =
          Multiplicative.ofAdd ((((r + 1 : ℕ+) : ℕ) : ℤ) * dir)
        rw [← ofAdd_add, PNat.add_coe, PNat.one_coe, Nat.cast_add, Nat.cast_one,
          add_one_mul (r : ℤ) dir]
      · exact he_idem.eq
  have hyI : y ∈ lowerIdeal K₀ := mem_lowerIdeal_of_mem_greenJClass heI hy
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Semigroup.exists_mul_mul_eq_mem_greenJClass
      (Semigroup.mem_greenJClass_iff.mp hy).symm (hI_reg e heI)
  have huI : u ∈ lowerIdeal K₀ := mem_lowerIdeal_of_mem_greenJClass heI hu
  have hvI : v ∈ lowerIdeal K₀ := mem_lowerIdeal_of_mem_greenJClass heI hv
  have hdecomp : mk₁ ((n : ℕ) * dir) y hyI =
      mk₁ 0 u huI * Semigroup.ppow e_dir n * mk₁ 0 v hvI := by
    rw [hppow n]
    apply Subtype.ext
    apply Prod.ext
    · change Multiplicative.ofAdd ((n : ℕ) * dir) =
        Multiplicative.ofAdd (0 : ℤ) * Multiplicative.ofAdd ((n : ℕ) * dir) *
          Multiplicative.ofAdd (0 : ℤ)
      rw [ofAdd_zero, one_mul, mul_one]
    · exact huv.symm
  have hzero_u : (φ (mk₁ 0 u huI)).1.1 = 1 :=
    (mulEquiv_subdirectPM_zero_layer φ (mk₁ 0 u huI)).mpr rfl
  have hzero_v : (φ (mk₁ 0 v hvI)).1.1 = 1 :=
    (mulEquiv_subdirectPM_zero_layer φ (mk₁ 0 v hvI)).mpr rfl
  have hmap_ppow : φ (Semigroup.ppow e_dir n) = Semigroup.ppow (φ e_dir) n :=
    Semigroup.map_ppow (φ : ↥P₁ →ₙ* ↥P₂) e_dir n
  change Multiplicative.toAdd (φ (mk₁ ((n : ℕ) * dir) y hyI)).1.1 =
    (n : ℕ) * Multiplicative.toAdd (φ e_dir).1.1
  rw [hdecomp, map_mul, map_mul, hmap_ppow]
  have hprod_fst : (φ (mk₁ 0 u huI) * Semigroup.ppow (φ e_dir) n * φ (mk₁ 0 v hvI)).1.1 =
      (Semigroup.ppow (φ e_dir) n).1.1 := by
    change (φ (mk₁ 0 u huI)).1.1 * (Semigroup.ppow (φ e_dir) n).1.1 *
        (φ (mk₁ 0 v hvI)).1.1 =
      (Semigroup.ppow (φ e_dir) n).1.1
    rw [hzero_u, hzero_v, one_mul, mul_one]
  rw [hprod_fst]
  have hppow_phi : ∀ m : ℕ+, Multiplicative.toAdd (Semigroup.ppow (φ e_dir) m).1.1 =
      (m : ℕ) * Multiplicative.toAdd (φ e_dir).1.1 := fun m ↦ by
    induction m using PNat.recOn with
    | one => rw [Semigroup.ppow_one, PNat.one_coe, Nat.cast_one, one_mul]
    | succ r ih =>
      rw [Semigroup.ppow_succ]
      change Multiplicative.toAdd ((Semigroup.ppow (φ e_dir) r).1.1 * (φ e_dir).1.1) = _
      rw [toAdd_mul, ih, PNat.add_coe, PNat.one_coe, Nat.cast_add, Nat.cast_one]
      exact (add_one_mul (r : ℤ) (Multiplicative.toAdd (φ e_dir).1.1)).symm
  exact hppow_phi n

/-- **Claim `cl:phike`**: On the ideal layer `ℤ × I`, any multiplicative isomorphism
`P_{M₁} ≃* P_{M₂}` acts on the integer coordinate by multiplication by `±1`. -/
theorem mulEquiv_subdirectPM_ideal_fst {S : Type*} [Semigroup S] [Finite S]
    {K₀ : Semigroup.GreenJPoset S}
    {hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀)}
    {hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀}
    (hI_reg : ∀ x ∈ lowerIdeal K₀, IsVonNeumannRegularElem x)
    {M₁ M₂ : Set ℤ} (hM₁_nonneg : ∀ m ∈ M₁, 0 ≤ m) {hM₁_zero : (0 : ℤ) ∈ M₁}
    (hM₂_nonneg : ∀ m ∈ M₂, 0 ≤ m) {hM₂_zero : (0 : ℤ) ∈ M₂}
    (φ : ↥(subdirectPM K₀ hI hK M₁ hM₁_zero) ≃* ↥(subdirectPM K₀ hI hK M₂ hM₂_zero))
    {x : S} (hx : x ∈ lowerIdeal K₀) (k : ℤ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ x' ∈ lowerIdeal K₀,
      (φ ⟨(Multiplicative.ofAdd k, x),
        (mem_subdirectPM_iff K₀ hI hK M₁ hM₁_zero).mpr (Or.inr (Or.inr hx))⟩).1 =
        (Multiplicative.ofAdd (ε * k), x') := by
  let P₁ := subdirectPM K₀ hI hK M₁ hM₁_zero
  let P₂ := subdirectPM K₀ hI hK M₂ hM₂_zero
  let mk₁ : ∀ k : ℤ, ∀ y ∈ lowerIdeal K₀, ↥P₁ := fun k y hy ↦
    ⟨(Multiplicative.ofAdd k, y),
      (mem_subdirectPM_iff K₀ hI hK M₁ hM₁_zero).mpr (Or.inr (Or.inr hy))⟩
  obtain ⟨e, heJ, he_idem⟩ :=
    Semigroup.exists_isIdempotentElem_mem_greenJClass_of_isVonNeumannRegularElem (hI_reg x hx)
  have heI : e ∈ lowerIdeal K₀ := mem_lowerIdeal_of_mem_greenJClass hx heJ
  let a : ℤ := Multiplicative.toAdd (φ (mk₁ 1 e heI)).1.1
  let b : ℤ := - Multiplicative.toAdd (φ (mk₁ (-1) e heI)).1.1
  have hpos_formula : ∀ {y : S} (hy : y ∈ Semigroup.greenJClass x) {k : ℤ}, 0 < k →
      Multiplicative.toAdd
        (φ (mk₁ k y (mem_lowerIdeal_of_mem_greenJClass hx hy))).1.1 = a * k := by
    intro y hy k hk
    have hy_e : y ∈ Semigroup.greenJClass e :=
      Semigroup.mem_greenJClass_iff.mpr
        ((Semigroup.mem_greenJClass_iff.mp hy).trans
          (Semigroup.mem_greenJClass_iff.mp heJ).symm)
    let n : ℕ+ := ⟨k.natAbs, Int.natAbs_pos.mpr hk.ne'⟩
    have hn_val : ((n : ℕ) : ℤ) = k := Int.natAbs_of_nonneg hk.le
    have hn_eq : ((n : ℕ) : ℤ) * 1 = k := by rw [mul_one, hn_val]
    have hf := ideal_dir_formula hI_reg φ he_idem heI 1 hy_e n
    simp only [hn_eq] at hf
    rw [hf, hn_val, mul_comm]
  have hneg_formula : ∀ {y : S} (hy : y ∈ Semigroup.greenJClass x) {k : ℤ}, k < 0 →
      Multiplicative.toAdd
        (φ (mk₁ k y (mem_lowerIdeal_of_mem_greenJClass hx hy))).1.1 = b * k := by
    intro y hy k hk
    have hy_e : y ∈ Semigroup.greenJClass e :=
      Semigroup.mem_greenJClass_iff.mpr
        ((Semigroup.mem_greenJClass_iff.mp hy).trans
          (Semigroup.mem_greenJClass_iff.mp heJ).symm)
    let n : ℕ+ := ⟨(-k).natAbs, Int.natAbs_pos.mpr (neg_ne_zero.mpr hk.ne)⟩
    have hnk : ((n : ℕ) : ℤ) = -k := Int.natAbs_of_nonneg (by omega)
    have hn_eq : ((n : ℕ) : ℤ) * (-1) = k := by rw [hnk]; omega
    have hf := ideal_dir_formula hI_reg φ he_idem heI (-1) hy_e n
    simp only [hn_eq] at hf
    have hb_eq : Multiplicative.toAdd (φ (mk₁ (-1) e heI)).1.1 = -b := by
      simp only [b, neg_neg]
    rw [hf, hnk]
    change (-k) * Multiplicative.toAdd (φ (mk₁ (-1) e heI)).1.1 = b * k
    rw [hb_eq, neg_mul_neg, mul_comm]
  have hsurj : ∀ m : ℤ,
      (∃ j : ℤ, 0 < j ∧ a * j = m) ∨ (∃ j : ℤ, j < 0 ∧ b * j = m) ∨ m = 0 := by
    intro m
    let p₀ : ↥P₁ := mk₁ 0 x hx
    have hzI : (φ p₀).1.2 ∈ lowerIdeal K₀ :=
      (mulEquiv_subdirectPM_ideal_layer hI_reg hM₁_nonneg hM₂_nonneg φ p₀).mpr hx
    let w : ↥P₂ := ⟨(Multiplicative.ofAdd m, (φ p₀).1.2),
      (mem_subdirectPM_iff K₀ hI hK M₂ hM₂_zero).mpr (Or.inr (Or.inr hzI))⟩
    have hJw : Semigroup.GreenJ w (φ p₀) :=
      (greenJ_subdirectPM_iff hI_reg hM₂_nonneg w (φ p₀)).mpr
        ⟨Semigroup.GreenJ.refl _, Or.inr ⟨hzI, hzI⟩⟩
    let p := φ.symm w
    have hJp : Semigroup.GreenJ p p₀ :=
      φ.greenJ_iff.mp (by simpa only [p, φ.apply_symm_apply] using hJw)
    have hp_snd_J : p.1.2 ∈ Semigroup.greenJClass x :=
      Semigroup.mem_greenJClass_iff.mpr ((greenJ_subdirectPM_iff hI_reg hM₁_nonneg p p₀).mp hJp).1
    have hpI : p.1.2 ∈ lowerIdeal K₀ := mem_lowerIdeal_of_mem_greenJClass hx hp_snd_J
    have hpm_eq : (φ p).1.1 = Multiplicative.ofAdd m :=
      congrArg (fun r : ↥P₂ ↦ r.1.1) (φ.apply_symm_apply w)
    have hp_eq : p = mk₁ (Multiplicative.toAdd p.1.1) p.1.2 hpI :=
      Subtype.ext (Prod.ext (ofAdd_toAdd p.1.1).symm rfl)
    rcases lt_trichotomy (Multiplicative.toAdd p.1.1) 0 with hlt | heq0 | hgt
    · refine Or.inr (Or.inl ⟨Multiplicative.toAdd p.1.1, hlt, ?_⟩)
      have hfm := hneg_formula hp_snd_J hlt
      rw [← hp_eq, hpm_eq, toAdd_ofAdd] at hfm
      exact hfm.symm
    · refine Or.inr (Or.inr ?_)
      have hp1 : p.1.1 = 1 := Multiplicative.toAdd.injective (by rw [heq0, toAdd_one])
      have hphi1 : (φ p).1.1 = 1 := (mulEquiv_subdirectPM_zero_layer φ p).mpr hp1
      rw [hpm_eq] at hphi1
      exact Multiplicative.ofAdd.injective (hphi1.trans ofAdd_zero.symm)
    · refine Or.inl ⟨Multiplicative.toAdd p.1.1, hgt, ?_⟩
      have hfm := hpos_formula hp_snd_J hgt
      rw [← hp_eq, hpm_eq, toAdd_ofAdd] at hfm
      exact hfm.symm
  have h1 := hsurj 1
  have hm1 := hsurj (-1)
  have mul_eq_one_pos : ∀ {u v : ℤ}, 0 < v → u * v = 1 → u = 1 := fun {u v} hv huv ↦ by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp huv with ⟨hu, _⟩ | ⟨_, hv'⟩
    · exact hu
    · omega
  have mul_eq_one_neg : ∀ {u v : ℤ}, v < 0 → u * v = 1 → u = -1 := fun {u v} hv huv ↦ by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp huv with ⟨_, hv'⟩ | ⟨hu, _⟩
    · omega
    · exact hu
  have mul_eq_neg_one_pos : ∀ {u v : ℤ}, 0 < v → u * v = -1 → u = -1 := fun {u v} hv huv ↦ by
    have huv' : (-u) * v = 1 := by rw [neg_mul, huv, neg_neg]
    have hu := mul_eq_one_pos hv huv'
    omega
  have mul_eq_neg_one_neg : ∀ {u v : ℤ}, v < 0 → u * v = -1 → u = 1 := fun {u v} hv huv ↦ by
    have huv' : (-u) * v = 1 := by rw [neg_mul, huv, neg_neg]
    have hu := mul_eq_one_neg hv huv'
    omega
  have ha_pm : a = 1 ∨ a = -1 := by
    rcases h1 with ⟨j₁, hj₁, ha₁⟩ | ⟨j₁, hj₁, hb₁⟩ | h0
    · exact Or.inl (mul_eq_one_pos hj₁ ha₁)
    · have hb_neg : b = -1 := mul_eq_one_neg hj₁ hb₁
      rcases hm1 with ⟨j₂, hj₂, ha₂⟩ | ⟨j₂, hj₂, hb₂⟩ | h0'
      · exact Or.inr (mul_eq_neg_one_pos hj₂ ha₂)
      · have hb_pos : b = 1 := mul_eq_neg_one_neg hj₂ hb₂
        omega
      · omega
    · omega
  have hb_pm : b = 1 ∨ b = -1 := by
    rcases hm1 with ⟨j₂, hj₂, ha₂⟩ | ⟨j₂, hj₂, hb₂⟩ | h0'
    · have ha_neg : a = -1 := mul_eq_neg_one_pos hj₂ ha₂
      rcases h1 with ⟨j₁, hj₁, ha₁⟩ | ⟨j₁, hj₁, hb₁⟩ | h0
      · have ha_pos : a = 1 := mul_eq_one_pos hj₁ ha₁
        omega
      · exact Or.inr (mul_eq_one_neg hj₁ hb₁)
      · omega
    · exact Or.inl (mul_eq_neg_one_neg hj₂ hb₂)
    · omega
  have hx_mem : x ∈ Semigroup.greenJClass x :=
    Semigroup.mem_greenJClass_iff.mpr (Semigroup.GreenJ.refl x)
  let res := φ (mk₁ k x hx)
  have hres_I : res.1.2 ∈ lowerIdeal K₀ :=
    (mulEquiv_subdirectPM_ideal_layer hI_reg hM₁_nonneg hM₂_nonneg φ (mk₁ k x hx)).mpr hx
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · refine ⟨b, hb_pm, res.1.2, hres_I, Prod.ext ?_ rfl⟩
    have hneg := hneg_formula hx_mem hk_neg
    exact Multiplicative.toAdd.injective (by rw [hneg, toAdd_ofAdd])
  · refine ⟨1, Or.inl rfl, res.1.2, hres_I, Prod.ext ?_ rfl⟩
    have h0 : res.1.1 = 1 := (mulEquiv_subdirectPM_zero_layer φ (mk₁ 0 x hx)).mpr rfl
    rw [h0, mul_zero, ofAdd_zero]
  · refine ⟨a, ha_pm, res.1.2, hres_I, Prod.ext ?_ rfl⟩
    have hpos := hpos_formula hx_mem hk_pos
    exact Multiplicative.toAdd.injective (by rw [hpos, toAdd_ofAdd])

/-- **Claim `cl:phimx`**: Any multiplicative isomorphism `P_{M₁} ≃* P_{M₂}` acts as the identity on
the first coordinate on `M₁ × K`. -/
theorem mulEquiv_subdirectPM_K_fst {S : Type*} [Semigroup S] [Finite S]
    {K₀ : Semigroup.GreenJPoset S}
    {hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀)}
    {hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀}
    (hI_reg : ∀ x ∈ lowerIdeal K₀, IsVonNeumannRegularElem x)
    {M₁ M₂ : Set ℤ} (hM₁_nonneg : ∀ m ∈ M₁, 0 ≤ m) {hM₁_zero : (0 : ℤ) ∈ M₁}
    (hM₂_nonneg : ∀ m ∈ M₂, 0 ≤ m) {hM₂_zero : (0 : ℤ) ∈ M₂}
    (φ : ↥(subdirectPM K₀ hI hK M₁ hM₁_zero) ≃* ↥(subdirectPM K₀ hI hK M₂ hM₂_zero))
    {m : ℤ} (hm : m ∈ M₁) {x : S} (hx : x ∈ classSet K₀) :
    (φ ⟨(Multiplicative.ofAdd m, x),
      (mem_subdirectPM_iff K₀ hI hK M₁ hM₁_zero).mpr (Or.inr (Or.inl ⟨hm, hx⟩))⟩).1.1 =
      Multiplicative.ofAdd m := by
  let p : ↥(subdirectPM K₀ hI hK M₁ hM₁_zero) :=
    ⟨(Multiplicative.ofAdd m, x),
      (mem_subdirectPM_iff K₀ hI hK M₁ hM₁_zero).mpr (Or.inr (Or.inl ⟨hm, hx⟩))⟩
  by_cases hm0 : m = 0
  · subst hm0
    have hp1 : p.1.1 = 1 := ofAdd_zero
    rw [(mulEquiv_subdirectPM_zero_layer φ p).mpr hp1, ofAdd_zero]
  · have hm_pos : 0 < m := lt_of_le_of_ne (hM₁_nonneg m hm) (Ne.symm hm0)
    have hposK : (Multiplicative.toAdd p.1.1 ∈ M₁ \ {0} ∧ p.1.2 ∈ classSet K₀) :=
      ⟨⟨by simpa only [p, toAdd_ofAdd] using hm,
        by simpa only [p, toAdd_ofAdd, Set.mem_singleton_iff] using hm0⟩, hx⟩
    have ha_mem := (mulEquiv_subdirectPM_posK_layer hI_reg hM₁_nonneg hM₂_nonneg φ p).mpr hposK
    let a : ℤ := Multiplicative.toAdd (φ p).1.1
    have ha_pos : 0 < a := lt_of_le_of_ne (hM₂_nonneg a ha_mem.1.1)
      (Ne.symm (by simpa only [Set.mem_singleton_iff] using ha_mem.1.2))
    have hxx : x * x ∈ lowerIdeal K₀ := hK x hx x hx
    obtain ⟨ε, hε, x'', hx'', hphi_sq⟩ :=
      mulEquiv_subdirectPM_ideal_fst hI_reg hM₁_nonneg hM₂_nonneg φ hxx (m + m)
    have hpp_eq : p * p = ⟨(Multiplicative.ofAdd (m + m), x * x),
        (mem_subdirectPM_iff K₀ hI hK M₁ hM₁_zero).mpr (Or.inr (Or.inr hxx))⟩ := by
      apply Subtype.ext
      apply Prod.ext
      · change Multiplicative.ofAdd m * Multiplicative.ofAdd m = Multiplicative.ofAdd (m + m)
        exact (ofAdd_add m m).symm
      · rfl
    have hfst_sq : a + a = ε * (m + m) := by
      have h1 := congrArg (fun r : Multiplicative ℤ × S ↦ Multiplicative.toAdd r.1) hphi_sq
      rw [← hpp_eq, map_mul] at h1
      change Multiplicative.toAdd ((φ p).1.1 * (φ p).1.1) =
        Multiplicative.toAdd (Multiplicative.ofAdd (ε * (m + m))) at h1
      rwa [toAdd_mul, toAdd_ofAdd] at h1
    have ham : a = m := by
      rcases hε with rfl | rfl <;> omega
    exact Multiplicative.toAdd.injective (ham.trans (toAdd_ofAdd m).symm)

/-- **Part (2)**: If `subdirectPM M₁` and `subdirectPM M₂` are multiplicatively isomorphic (with
`M₁, M₂ ⊆ ℕ₀` containing `0` and all elements of `lowerIdeal K₀` regular), then `M₁ = M₂`. -/
theorem eq_of_mulEquiv_subdirectPM {S : Type*} [Semigroup S] [Finite S]
    {K₀ : Semigroup.GreenJPoset S}
    {hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀)}
    {hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀}
    (hI_reg : ∀ x ∈ lowerIdeal K₀, IsVonNeumannRegularElem x)
    {M₁ M₂ : Set ℤ} (hM₁_nonneg : ∀ m ∈ M₁, 0 ≤ m) (hM₁_zero : (0 : ℤ) ∈ M₁)
    (hM₂_nonneg : ∀ m ∈ M₂, 0 ≤ m) (hM₂_zero : (0 : ℤ) ∈ M₂)
    (hiso : Nonempty (↥(subdirectPM K₀ hI hK M₁ hM₁_zero) ≃*
      ↥(subdirectPM K₀ hI hK M₂ hM₂_zero))) :
    M₁ = M₂ := by
  have hsub : ∀ {A B : Set ℤ} (hA_nonneg : ∀ m ∈ A, 0 ≤ m) (hA_zero : (0 : ℤ) ∈ A)
      (hB_nonneg : ∀ m ∈ B, 0 ≤ m) (hB_zero : (0 : ℤ) ∈ B),
      (↥(subdirectPM K₀ hI hK A hA_zero) ≃* ↥(subdirectPM K₀ hI hK B hB_zero)) → A ⊆ B := by
    intro A B hA_nonneg hA_zero hB_nonneg hB_zero ψ m hm
    by_cases hm0 : m = 0
    · exact hm0 ▸ hB_zero
    · obtain ⟨x, hx⟩ := classSet_nonempty K₀
      let p : ↥(subdirectPM K₀ hI hK A hA_zero) :=
        ⟨(Multiplicative.ofAdd m, x),
          (mem_subdirectPM_iff K₀ hI hK A hA_zero).mpr (Or.inr (Or.inl ⟨hm, hx⟩))⟩
      have hposK : Multiplicative.toAdd p.1.1 ∈ A \ {0} ∧ p.1.2 ∈ classSet K₀ :=
        ⟨⟨by simpa only [p, toAdd_ofAdd] using hm,
          by simpa only [p, toAdd_ofAdd, Set.mem_singleton_iff] using hm0⟩, hx⟩
      have hmemB := (mulEquiv_subdirectPM_posK_layer hI_reg hA_nonneg hB_nonneg ψ p).mpr hposK
      have hfst := mulEquiv_subdirectPM_K_fst hI_reg hA_nonneg hB_nonneg ψ hm hx
      have hfst_eq : Multiplicative.toAdd (ψ p).1.1 = m := by
        simp only [p, hfst, toAdd_ofAdd]
      exact hfst_eq ▸ hmemB.1.1
  obtain ⟨φ⟩ := hiso
  exact Set.Subset.antisymm (hsub hM₁_nonneg hM₁_zero hM₂_nonneg hM₂_zero φ)
    (hsub hM₂_nonneg hM₂_zero hM₁_nonneg hM₁_zero φ.symm)

end RigidityClaims

/-! ### 5. Main Theorem (`pro:nonreg`): Uncountably Many Non-Isomorphic Subdirect Products -/

section MainNonregularTheorem

/-- **Proposition `pro:nonreg` (quotient of isomorphism classes)**: If `S` is a finite non-regular
semigroup, then the set of subdirect products in `Multiplicative ℤ × S` has uncountably many
multiplicative isomorphism classes. -/
theorem not_countable_quotient_isoSetoidOn_isSubdirectProduct_of_not_isRegular
    {S : Type*} [Semigroup S] [Finite S] (hnonreg : ¬ Semigroup.IsRegular S) :
    ¬ Countable (Quotient (Subsemigroup.isoSetoidOn
      {T : Subsemigroup (Multiplicative ℤ × S) | T.IsSubdirectProduct})) := by
  obtain ⟨K₀, hK_not, hK_min⟩ := exists_minimal_nonregular_greenJPoset hnonreg
  have hI : Semigroup.IsTwoSidedIdeal (lowerIdeal K₀) := isTwoSidedIdeal_lowerIdeal K₀
  have hK_reg : ∀ x ∈ classSet K₀, ¬ IsVonNeumannRegularElem x :=
    fun x hx ↦ not_isVonNeumannRegularElem_of_mem_classSet hK_not hx
  have hK : ∀ k₁ ∈ classSet K₀, ∀ k₂ ∈ classSet K₀, k₁ * k₂ ∈ lowerIdeal K₀ :=
    fun _ hk₁ _ hk₂ ↦ mul_mem_lowerIdeal_of_mem_classSet hK_reg hk₁ hk₂
  have hI_reg : ∀ x ∈ lowerIdeal K₀, IsVonNeumannRegularElem x :=
    fun _ hx ↦ isVonNeumannRegularElem_of_mem_lowerIdeal hK_min hx
  have hIne : (lowerIdeal K₀).Nonempty := lowerIdeal_nonempty hK_reg
  let M : Set ℕ → Set ℤ := fun A ↦ insert (0 : ℤ) ((fun n : ℕ ↦ (n : ℤ) + 1) '' A)
  have hM_nonneg : ∀ A : Set ℕ, ∀ m ∈ M A, 0 ≤ m := by
    rintro A m (rfl | ⟨n, -, rfl⟩)
    · exact le_rfl
    · dsimp only
      omega
  have hM_zero : ∀ A : Set ℕ, (0 : ℤ) ∈ M A := fun A ↦ Set.mem_insert 0 _
  have hM_inj : Function.Injective M := by
    intro A₁ A₂ hA
    ext n
    have hmem : ((n : ℤ) + 1 ∈ M A₁) ↔ ((n : ℤ) + 1 ∈ M A₂) := by rw [hA]
    have hiff : ∀ A : Set ℕ, ((n : ℤ) + 1 ∈ M A) ↔ n ∈ A := fun A ↦ by
      refine ⟨fun hm ↦ ?_, fun hn ↦ Or.inr ⟨n, hn, rfl⟩⟩
      rcases hm with h0 | ⟨k, hk, hkn⟩
      · omega
      · dsimp only at hkn
        have hkn_nat : k = n := by omega
        exact hkn_nat ▸ hk
    rwa [hiff A₁, hiff A₂] at hmem
  have hUnc : Uncountable (Set ℕ) := not_countable_iff.mp fun hcnt ↦ by
    obtain ⟨f, hf⟩ := exists_injective_nat (Set ℕ)
    exact Function.cantor_injective f hf
  exact @Subsemigroup.not_countable_quotient_isoSetoidOn_of_iso_imp_eq
    (Multiplicative ℤ × S) (Set ℕ) _ hUnc
    {T : Subsemigroup (Multiplicative ℤ × S) | T.IsSubdirectProduct}
    (fun A ↦ subdirectPM K₀ hI hK (M A) (hM_zero A))
    (fun A ↦ isSubdirectProduct_subdirectPM K₀ hI hK hIne (M A) (hM_zero A))
    (fun A₁ A₂ hiso ↦ hM_inj (eq_of_mulEquiv_subdirectPM hI_reg
      (hM_nonneg A₁) (hM_zero A₁) (hM_nonneg A₂) (hM_zero A₂) hiso))

/-- **Proposition `pro:nonreg` (collection of subdirect products)**: If `S` is a finite non-regular
semigroup, then `Multiplicative ℤ × S` contains uncountably many subdirect products. -/
theorem not_countable_setOf_isSubdirectProduct_of_not_isRegular
    {S : Type*} [Semigroup S] [Finite S] (hnonreg : ¬ Semigroup.IsRegular S) :
    ¬ ({T : Subsemigroup (Multiplicative ℤ × S) | T.IsSubdirectProduct}).Countable :=
  fun hcnt ↦ not_countable_quotient_isoSetoidOn_isSubdirectProduct_of_not_isRegular hnonreg
    (Subsemigroup.countable_quotient_isoSetoidOn_of_countable hcnt)

end MainNonregularTheorem

/-! ### 6. Concrete `[Nontrivial]` Witnesses on `FinMonogenic 2 1` -/

section NontrivialWitnesses

private lemma not_isVonNeumannRegularElem_classSet_finMonogenic_two_one :
    ∀ x ∈ classSet (Semigroup.GreenJPoset.mk (Semigroup.FinMonogenic.gen :
      Semigroup.FinMonogenic 2 1)), ¬ IsVonNeumannRegularElem x := fun x hx ↦ by
  have hxJ : x ∈ Semigroup.greenJClass
      (Semigroup.FinMonogenic.gen : Semigroup.FinMonogenic 2 1) :=
    Semigroup.GreenJPoset.mem_greenJClass_iff_mk_eq.mpr (mem_classSet_iff.mp hx)
  rw [Semigroup.greenJClass_gen_finMonogenic_two_one, Set.mem_singleton_iff] at hxJ
  exact hxJ ▸ Semigroup.not_isVonNeumannRegularElem_gen_finMonogenic_two_one

/-- Every element in `lowerIdeal (GreenJPoset.mk FinMonogenic.gen)` for `FinMonogenic 2 1` is
von Neumann regular. -/
theorem isVonNeumannRegularElem_of_mem_lowerIdeal_finMonogenic_two_one :
    ∀ x ∈ lowerIdeal (Semigroup.GreenJPoset.mk (Semigroup.FinMonogenic.gen :
      Semigroup.FinMonogenic 2 1)), IsVonNeumannRegularElem x := fun x hx ↦ by
  have hlt : Semigroup.GreenJPoset.mk x <
      Semigroup.GreenJPoset.mk (Semigroup.FinMonogenic.gen : Semigroup.FinMonogenic 2 1) :=
    mem_lowerIdeal_iff.mp hx
  have hx_ne : x ≠ Semigroup.FinMonogenic.gen := fun heq ↦ by
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hx_val : x.val.1 = 1 := by
    have hlt2 : x.val.1 < 2 := x.val.2
    have hx0 : x.val.1 ≠ 0 := fun h0 ↦ hx_ne (by
      ext
      rw [Semigroup.FinMonogenic.val_gen]
      exact h0)
    omega
  have hx_eq : x = (⟨⟨1, by decide⟩⟩ : Semigroup.FinMonogenic 2 1) := by
    ext
    exact hx_val
  have hx_ker : x ∈ Semigroup.kernelIdeal (Semigroup.FinMonogenic 2 1) := by
    rw [Semigroup.kernelIdeal_finMonogenic_two_one, Set.mem_singleton_iff]
    exact hx_eq
  exact Semigroup.isVonNeumannRegularElem_of_mem_kernelIdeal hx_ker

/-- Multiplying any two elements of `classSet (GreenJPoset.mk FinMonogenic.gen)` in
`FinMonogenic 2 1` lands in `lowerIdeal`. -/
theorem mul_mem_lowerIdeal_finMonogenic_two_one :
    ∀ k₁ ∈ classSet (Semigroup.GreenJPoset.mk (Semigroup.FinMonogenic.gen :
        Semigroup.FinMonogenic 2 1)),
      ∀ k₂ ∈ classSet (Semigroup.GreenJPoset.mk (Semigroup.FinMonogenic.gen :
        Semigroup.FinMonogenic 2 1)),
        k₁ * k₂ ∈ lowerIdeal (Semigroup.GreenJPoset.mk (Semigroup.FinMonogenic.gen :
          Semigroup.FinMonogenic 2 1)) :=
  fun _ hk₁ _ hk₂ ↦
    mul_mem_lowerIdeal_of_mem_classSet not_isVonNeumannRegularElem_classSet_finMonogenic_two_one
      hk₁ hk₂

/-- In `FinMonogenic 2 1`, `lowerIdeal (GreenJPoset.mk FinMonogenic.gen)` is nonempty. -/
theorem lowerIdeal_nonempty_finMonogenic_two_one :
    (lowerIdeal (Semigroup.GreenJPoset.mk (Semigroup.FinMonogenic.gen :
      Semigroup.FinMonogenic 2 1))).Nonempty :=
  lowerIdeal_nonempty not_isVonNeumannRegularElem_classSet_finMonogenic_two_one

/-- Concrete `[Nontrivial]` instantiation of `subdirectPM` and `isSubdirectProduct_subdirectPM`
on `FinMonogenic 2 1` at `K₀ = GreenJPoset.mk FinMonogenic.gen` for any `M ⊆ ℕ₀` containing `0`. -/
theorem isSubdirectProduct_subdirectPM_finMonogenic_two_one
    (M : Set ℤ) (hM_zero : (0 : ℤ) ∈ M) :
    let K₀ : Semigroup.GreenJPoset (Semigroup.FinMonogenic 2 1) :=
      Semigroup.GreenJPoset.mk Semigroup.FinMonogenic.gen
    Subsemigroup.IsSubdirectProduct
      (subdirectPM K₀ (isTwoSidedIdeal_lowerIdeal K₀)
        mul_mem_lowerIdeal_finMonogenic_two_one M hM_zero) :=
  isSubdirectProduct_subdirectPM _ (isTwoSidedIdeal_lowerIdeal _)
    mul_mem_lowerIdeal_finMonogenic_two_one lowerIdeal_nonempty_finMonogenic_two_one M hM_zero

/-- Concrete `[Nontrivial]` separation witness on `FinMonogenic 2 1`: `subdirectPM` at `{0}` and
`{0, 1}` are non-isomorphic subdirect products of `Multiplicative ℤ × FinMonogenic 2 1`. -/
theorem not_mulEquiv_subdirectPM_finMonogenic_two_one :
    let K₀ : Semigroup.GreenJPoset (Semigroup.FinMonogenic 2 1) :=
      Semigroup.GreenJPoset.mk Semigroup.FinMonogenic.gen
    let hI := isTwoSidedIdeal_lowerIdeal K₀
    let hK := mul_mem_lowerIdeal_finMonogenic_two_one
    IsEmpty
      (↥(subdirectPM K₀ hI hK ({0} : Set ℤ) (Set.mem_singleton 0)) ≃*
       ↥(subdirectPM K₀ hI hK ({0, 1} : Set ℤ) (Set.mem_insert 0 _))) := by
  intro K₀ hI hK
  refine ⟨fun φ ↦ ?_⟩
  have heq := eq_of_mulEquiv_subdirectPM
    isVonNeumannRegularElem_of_mem_lowerIdeal_finMonogenic_two_one
    (fun m hm ↦ by rw [Set.mem_singleton_iff.mp hm]) (Set.mem_singleton 0)
    (fun m hm ↦ by
      rcases Set.mem_insert_iff.mp hm with rfl | hm1
      · exact le_rfl
      · rw [Set.mem_singleton_iff.mp hm1]; exact zero_le_one)
    (Set.mem_insert 0 _) ⟨φ⟩
  have h1 : (1 : ℤ) ∈ ({0} : Set ℤ) := heq ▸ Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
  rw [Set.mem_singleton_iff] at h1
  omega

/-- Concrete `[Nontrivial]` witness of Proposition `pro:nonreg`:
`Multiplicative ℤ × FinMonogenic 2 1` has uncountably many subdirect products up to isomorphism. -/
theorem not_countable_quotient_isoSetoidOn_isSubdirectProduct_finMonogenic_two_one :
    Nontrivial (Semigroup.FinMonogenic 2 1) ∧
    ¬ Countable (Quotient (Subsemigroup.isoSetoidOn
      {T : Subsemigroup (Multiplicative ℤ × Semigroup.FinMonogenic 2 1) |
        T.IsSubdirectProduct})) :=
  ⟨Semigroup.nontrivial_finMonogenic_two_one,
    not_countable_quotient_isoSetoidOn_isSubdirectProduct_of_not_isRegular
      Semigroup.not_isRegular_finMonogenic_two_one⟩

end NontrivialWitnesses

end Papers.arxiv_2404_18122
