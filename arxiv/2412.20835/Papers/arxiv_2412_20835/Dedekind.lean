module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery Isaev, "A Constructive Approach to
   Complete Spaces", arXiv:2412.20835 (v1), https://arxiv.org/abs/2412.20835. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20835.Filters

/-!
# Dedekind Cuts, Dedekind Filters, and Regular Cauchy Filters on `ℚ`

This module formalizes two-sided Dedekind cuts on `ℚ`, Dedekind filters on `ℚ`, the bijection
between Dedekind cuts and Dedekind filters, the characterization of Dedekind filters as regular
Cauchy filters on the metric cover space `ℚ`, and the canonical equivalence with Mathlib's `ℝ` under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.20835».DedekindCut`: two-sided located rounded disjoint inhabited Dedekind
  cuts `(lower, upper)` of rational numbers.
- `Papers.«arxiv-2412.20835».IsDedekindFilter`, `Papers.«arxiv-2412.20835».DedekindFilter`:
  Dedekind filters on `ℚ` satisfying `(DE)`, `(DR)`, and `(DT)`.
- `Papers.«arxiv-2412.20835».dedekindCutEquivFilter`: equivalence between `DedekindCut` and
  `DedekindFilter`.
- `Papers.«arxiv-2412.20835».isDedekindFilter_iff_isRegularCauchyFilter`,
  `Papers.«arxiv-2412.20835».dedekindFilterEquivRegularCauchyFilter`,
  `Papers.«arxiv-2412.20835».dedekindCutEquivRegularCauchyFilter`: equivalence between Dedekind
  filters (and Dedekind cuts) and regular Cauchy filters on `ℚ`.
- `Papers.«arxiv-2412.20835».dedekindCutEquivReal`,
  `Papers.«arxiv-2412.20835».regularCauchyFilterRatEquivReal`: canonical equivalences with `ℝ`.

## Source correspondence

Corresponds to the second half of Section 4 (`\label{sec:filters}`, lines 694–770 of
`cover-spaces.tex` in `arXiv:2412.20835v1`):
- Dedekind cuts (`\axitem{DI}`, `\axitem{DL}`, `\axitem{DU}`, `\axitem{DD}`, `\axitem{DS}`) and
  Dedekind filters (`\axitem{DE}`, `\axitem{DR}`, `\axitem{DT}`): lines 694–711.
- Bijection between Dedekind cuts and Dedekind filters (`\label{prop:dedekind-cuts-filters}`):
  lines 713–737.
- Equivalence between Dedekind filters and regular Cauchy filters on `ℚ`
  (`\label{prop:dedekind-cauchy}`): lines 739–770.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_20835

open Filter Set Topology

/-! ### Dedekind cuts and Dedekind filters on `ℚ` -/

/-- A Dedekind cut `(lower, upper)` of rational numbers satisfying inhabitedness `(DI)`, strict
open-endpoint characterizations `(DL)` and `(DU)`, disjointness `(DD)`, and locatedness `(DS)`. -/
@[ext]
structure DedekindCut where
  /-- The lower cut $L \subseteq \mathbb{Q}$. -/
  lower : Set ℚ
  /-- The upper cut $U \subseteq \mathbb{Q}$. -/
  upper : Set ℚ
  /-- `(DI)` The lower cut is nonempty. -/
  lower_nonempty : lower.Nonempty
  /-- `(DI)` The upper cut is nonempty. -/
  upper_nonempty : upper.Nonempty
  /-- `(DL)` `a ∈ lower` if and only if there exists `b > a` in `lower`. -/
  mem_lower_iff : ∀ a : ℚ, a ∈ lower ↔ ∃ b > a, b ∈ lower
  /-- `(DU)` `a ∈ upper` if and only if there exists `b < a` in `upper`. -/
  mem_upper_iff : ∀ a : ℚ, a ∈ upper ↔ ∃ b < a, b ∈ upper
  /-- `(DD)` The lower and upper cuts are disjoint. -/
  disjoint : Disjoint lower upper
  /-- `(DS)` Locatedness: if `a < b`, then `a ∈ lower` or `b ∈ upper`. -/
  located : ∀ ⦃a b : ℚ⦄, a < b → a ∈ lower ∨ b ∈ upper

/-- No rational belongs to both `D.lower` and `D.upper`. -/
theorem DedekindCut.not_mem_both (D : DedekindCut) {a : ℚ}
    (haL : a ∈ D.lower) (haU : a ∈ D.upper) : False :=
  Set.disjoint_left.mp D.disjoint haL haU

/-- `D.lower` is strictly downward-closed. -/
theorem DedekindCut.lower_mono_lt (D : DedekindCut) {a b : ℚ}
    (hab : a < b) (hb : b ∈ D.lower) : a ∈ D.lower :=
  (D.mem_lower_iff a).mpr ⟨b, hab, hb⟩

/-- `D.lower` is downward-closed. -/
theorem DedekindCut.lower_mono (D : DedekindCut) {a b : ℚ}
    (hab : a ≤ b) (hb : b ∈ D.lower) : a ∈ D.lower := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact hb
  · exact D.lower_mono_lt hlt hb

/-- `D.upper` is strictly upward-closed. -/
theorem DedekindCut.upper_mono_lt (D : DedekindCut) {a b : ℚ}
    (hba : b < a) (hb : b ∈ D.upper) : a ∈ D.upper :=
  (D.mem_upper_iff a).mpr ⟨b, hba, hb⟩

/-- `D.upper` is upward-closed. -/
theorem DedekindCut.upper_mono (D : DedekindCut) {a b : ℚ}
    (hba : b ≤ a) (hb : b ∈ D.upper) : a ∈ D.upper := by
  rcases hba.eq_or_lt with rfl | hlt
  · exact hb
  · exact D.upper_mono_lt hlt hb

/-- Every element of `D.lower` is strictly less than every element of `D.upper`. -/
theorem DedekindCut.lt_of_mem_lower_mem_upper (D : DedekindCut) {a b : ℚ}
    (ha : a ∈ D.lower) (hb : b ∈ D.upper) : a < b := by
  by_contra h
  exact D.not_mem_both ha (D.upper_mono (not_lt.mp h) hb)

/-- Every Dedekind cut admits lower and upper elements arbitrarily close to one another. -/
theorem DedekindCut.exists_sub_lt (D : DedekindCut) {ε : ℚ} (hε : 0 < ε) :
    ∃ a ∈ D.lower, ∃ b ∈ D.upper, b - a < ε := by
  let δ : ℚ := ε / 3
  have hδ : 0 < δ := by positivity
  have step : ∀ (n : ℕ) {a b : ℚ}, a ∈ D.lower → b ∈ D.upper → b - a ≤ n * δ →
      ∃ a' ∈ D.lower, ∃ b' ∈ D.upper, b' - a' < ε := by
    intro n
    induction n with
    | zero =>
      intro a b ha hb hle
      have hab : a < b := D.lt_of_mem_lower_mem_upper ha hb
      simp only [Nat.cast_zero, zero_mul] at hle
      linarith
    | succ n ih =>
      intro a b ha hb hle
      have hxy : a + δ < a + 2 * δ := by linarith
      rcases D.located hxy with hx | hy
      · refine ih hx hb ?_
        push_cast at hle
        linarith
      · exact ⟨a, ha, a + 2 * δ, hy, by dsimp [δ]; linarith⟩
  obtain ⟨a₀, ha₀⟩ := D.lower_nonempty
  obtain ⟨b₀, hb₀⟩ := D.upper_nonempty
  obtain ⟨n, hn⟩ := exists_nat_ge ((b₀ - a₀) / δ)
  have hbound : b₀ - a₀ ≤ n * δ := (div_le_iff₀ hδ).mp hn
  exact step n ha₀ hb₀ hbound

/-- A filter `F` on `ℚ` is a Dedekind filter if it contains arbitrarily small open intervals `(DE)`,
strictly shrinks open-interval members `(DR)`, and has a basis of open intervals `(DT)`. -/
def IsDedekindFilter (F : Filter ℚ) : Prop :=
  (∀ ε : ℚ, 0 < ε → ∃ a : ℚ, Set.Ioo a (a + ε) ∈ F) ∧
    (∀ a d : ℚ, Set.Ioo a d ∈ F →
      ∃ b c : ℚ, a < b ∧ b < c ∧ c < d ∧ Set.Ioo b c ∈ F) ∧
    (∀ ⦃U : Set ℚ⦄, U ∈ F → ∃ a b : ℚ, Set.Ioo a b ∈ F ∧ Set.Ioo a b ⊆ U)

/-- Definitional equality for `IsDedekindFilter`. -/
theorem isDedekindFilter_def (F : Filter ℚ) :
    IsDedekindFilter F =
      ((∀ ε : ℚ, 0 < ε → ∃ a : ℚ, Set.Ioo a (a + ε) ∈ F) ∧
        (∀ a d : ℚ, Set.Ioo a d ∈ F →
          ∃ b c : ℚ, a < b ∧ b < c ∧ c < d ∧ Set.Ioo b c ∈ F) ∧
        (∀ ⦃U : Set ℚ⦄, U ∈ F → ∃ a b : ℚ, Set.Ioo a b ∈ F ∧ Set.Ioo a b ⊆ U)) := rfl

/-- Unfolding characterization of `IsDedekindFilter`. -/
@[simp, grind =]
theorem isDedekindFilter_iff {F : Filter ℚ} :
    IsDedekindFilter F ↔
      (∀ ε : ℚ, 0 < ε → ∃ a : ℚ, Set.Ioo a (a + ε) ∈ F) ∧
        (∀ a d : ℚ, Set.Ioo a d ∈ F →
          ∃ b c : ℚ, a < b ∧ b < c ∧ c < d ∧ Set.Ioo b c ∈ F) ∧
        (∀ ⦃U : Set ℚ⦄, U ∈ F → ∃ a b : ℚ, Set.Ioo a b ∈ F ∧ Set.Ioo a b ⊆ U) := Iff.rfl

/-- If `F` is a Dedekind filter and `Set.Ioo a d ∈ F`, then `a < d`. -/
theorem IsDedekindFilter.lt_of_Ioo_mem {F : Filter ℚ} (hF : IsDedekindFilter F)
    {a d : ℚ} (had : Set.Ioo a d ∈ F) : a < d := by
  obtain ⟨b, c, hab, hbc, hcd, _⟩ := hF.2.1 a d had
  linarith

/-- Every Dedekind filter is proper (`(DR)` rules out `Set.Ioo 0 0 = ∅ ∈ F`). -/
theorem IsDedekindFilter.isProperFilter {F : Filter ℚ} (hF : IsDedekindFilter F) :
    IsProperFilter F := by
  rw [isProperFilter_iff_empty_notMem]
  intro hempty
  have h0 : Set.Ioo (0 : ℚ) 0 ∈ F := by simpa using hempty
  exact lt_irrefl (0 : ℚ) (hF.lt_of_Ioo_mem h0)

/-- Bundled Dedekind filter on `ℚ`. -/
@[ext]
structure DedekindFilter where
  /-- The underlying filter on `ℚ`. -/
  toFilter : Filter ℚ
  /-- Proof that `toFilter` is a Dedekind filter. -/
  isDedekindFilter' : IsDedekindFilter toFilter

/-- `SetLike` instance identifying a bundled `DedekindFilter` with its member sets. -/
instance : SetLike DedekindFilter (Set ℚ) where
  coe F := F.toFilter.sets
  coe_injective _ _ h := DedekindFilter.ext (Filter.sets_injective h)

@[simp]
theorem DedekindFilter.mem_toFilter_iff {F : DedekindFilter} {U : Set ℚ} :
    U ∈ F.toFilter ↔ U ∈ F := Iff.rfl

@[simp]
theorem DedekindFilter.mem_mk {F : Filter ℚ} {hF : IsDedekindFilter F} {U : Set ℚ} :
    U ∈ (⟨F, hF⟩ : DedekindFilter) ↔ U ∈ F := Iff.rfl

/-- Every bundled `DedekindFilter` satisfies `IsDedekindFilter`. -/
theorem DedekindFilter.isDedekindFilter (F : DedekindFilter) : IsDedekindFilter F.toFilter :=
  F.isDedekindFilter'

/-- Every bundled `DedekindFilter` is proper. -/
theorem DedekindFilter.isProperFilter (F : DedekindFilter) : IsProperFilter F.toFilter :=
  F.isDedekindFilter'.isProperFilter

/-! ### Bijection between Dedekind cuts and Dedekind filters -/

/-- The filter $F(L, U)$ generated by open intervals `(a, b)` with `a ∈ D.lower` and
`b ∈ D.upper`. -/
def DedekindCut.toFilter (D : DedekindCut) : Filter ℚ where
  sets := {V : Set ℚ | ∃ a ∈ D.lower, ∃ b ∈ D.upper, Set.Ioo a b ⊆ V}
  univ_sets :=
    let ⟨a, ha⟩ := D.lower_nonempty
    let ⟨b, hb⟩ := D.upper_nonempty
    ⟨a, ha, b, hb, subset_univ _⟩
  sets_of_superset := fun ⟨a, ha, b, hb, hsub⟩ hVW ↦ ⟨a, ha, b, hb, hsub.trans hVW⟩
  inter_sets := by
    rintro V₁ V₂ ⟨a₁, ha₁, b₁, hb₁, h₁⟩ ⟨a₂, ha₂, b₂, hb₂, h₂⟩
    have ha : max a₁ a₂ ∈ D.lower := by
      rcases max_choice a₁ a₂ with h | h <;> rwa [h]
    have hb : min b₁ b₂ ∈ D.upper := by
      rcases min_choice b₁ b₂ with h | h <;> rwa [h]
    refine ⟨max a₁ a₂, ha, min b₁ b₂, hb, ?_⟩
    rintro x ⟨hx₁, hx₂⟩
    exact ⟨h₁ ⟨lt_of_le_of_lt (le_max_left _ _) hx₁, lt_of_lt_of_le hx₂ (min_le_left _ _)⟩,
      h₂ ⟨lt_of_le_of_lt (le_max_right _ _) hx₁, lt_of_lt_of_le hx₂ (min_le_right _ _)⟩⟩

@[simp]
theorem DedekindCut.mem_toFilter_iff {D : DedekindCut} {V : Set ℚ} :
    V ∈ D.toFilter ↔ ∃ a ∈ D.lower, ∃ b ∈ D.upper, Set.Ioo a b ⊆ V := Iff.rfl

/-- An open interval `(a, d)` belongs to `D.toFilter` if and only if `a ∈ D.lower` and
`d ∈ D.upper`. -/
theorem DedekindCut.Ioo_mem_toFilter_iff {D : DedekindCut} {a d : ℚ} :
    Set.Ioo a d ∈ D.toFilter ↔ a ∈ D.lower ∧ d ∈ D.upper := by
  constructor
  · rintro ⟨a', ha', d', hd', hsub⟩
    have hlt : a' < d' := D.lt_of_mem_lower_mem_upper ha' hd'
    have ha : a ≤ a' := by
      by_contra h
      push Not at h
      let m : ℚ := min d' a
      have hm1 : a' < m := lt_min hlt h
      have hx : (a' + m) / 2 ∈ Set.Ioo a' d' := ⟨by linarith, by linarith [min_le_left d' a]⟩
      have hx' : (a' + m) / 2 ∈ Set.Ioo a d := hsub hx
      linarith [hx'.1, min_le_right d' a]
    have hd : d' ≤ d := by
      by_contra h
      push Not at h
      let M : ℚ := max a' d
      have hM2 : M < d' := max_lt hlt h
      have hx : (M + d') / 2 ∈ Set.Ioo a' d' := ⟨by linarith [le_max_left a' d], by linarith⟩
      have hx' : (M + d') / 2 ∈ Set.Ioo a d := hsub hx
      linarith [hx'.2, le_max_right a' d]
    exact ⟨D.lower_mono ha ha', D.upper_mono hd hd'⟩
  · exact fun ⟨ha, hd⟩ ↦ ⟨a, ha, d, hd, Subset.rfl⟩

/-- For every Dedekind cut `D`, `D.toFilter` is a Dedekind filter. -/
theorem DedekindCut.isDedekindFilter_toFilter (D : DedekindCut) : IsDedekindFilter D.toFilter := by
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨a, ha, b, hb, hba⟩ := D.exists_sub_lt hε
    exact ⟨a, D.Ioo_mem_toFilter_iff.mpr ⟨ha, D.upper_mono_lt (by linarith) hb⟩⟩
  · intro a d had
    obtain ⟨ha, hd⟩ := D.Ioo_mem_toFilter_iff.mp had
    obtain ⟨b, hab, hb⟩ := (D.mem_lower_iff a).mp ha
    obtain ⟨c, hcd, hc⟩ := (D.mem_upper_iff d).mp hd
    exact ⟨b, c, hab, D.lt_of_mem_lower_mem_upper hb hc, hcd, D.Ioo_mem_toFilter_iff.mpr ⟨hb, hc⟩⟩
  · rintro U ⟨a, ha, b, hb, hsub⟩
    exact ⟨a, b, D.Ioo_mem_toFilter_iff.mpr ⟨ha, hb⟩, hsub⟩

/-- Bundled `DedekindFilter` associated to a `DedekindCut`. -/
def DedekindCut.toDedekindFilter (D : DedekindCut) : DedekindFilter :=
  ⟨D.toFilter, D.isDedekindFilter_toFilter⟩

/-- Lower cut $L_F = \{a \in \mathbb{Q} \mid \exists b, (a, b) \in F\}$ associated to a filter `F`
on `ℚ`. -/
def dedekindLower (F : Filter ℚ) : Set ℚ :=
  {a : ℚ | ∃ b : ℚ, Set.Ioo a b ∈ F}

/-- Upper cut $U_F = \{b \in \mathbb{Q} \mid \exists a, (a, b) \in F\}$ associated to a filter `F`
on `ℚ`. -/
def dedekindUpper (F : Filter ℚ) : Set ℚ :=
  {b : ℚ | ∃ a : ℚ, Set.Ioo a b ∈ F}

theorem dedekindLower_def (F : Filter ℚ) :
    dedekindLower F = {a : ℚ | ∃ b : ℚ, Set.Ioo a b ∈ F} := rfl

theorem dedekindUpper_def (F : Filter ℚ) :
    dedekindUpper F = {b : ℚ | ∃ a : ℚ, Set.Ioo a b ∈ F} := rfl

@[simp]
theorem mem_dedekindLower_iff {F : Filter ℚ} {a : ℚ} :
    a ∈ dedekindLower F ↔ ∃ b : ℚ, Set.Ioo a b ∈ F := Iff.rfl

@[simp]
theorem mem_dedekindUpper_iff {F : Filter ℚ} {b : ℚ} :
    b ∈ dedekindUpper F ↔ ∃ a : ℚ, Set.Ioo a b ∈ F := Iff.rfl

/-- `DedekindCut` constructed from a Dedekind filter `F`. -/
def IsDedekindFilter.toDedekindCut {F : Filter ℚ} (hF : IsDedekindFilter F) : DedekindCut where
  lower := dedekindLower F
  upper := dedekindUpper F
  lower_nonempty := by
    obtain ⟨a, ha⟩ := hF.1 1 one_pos
    exact ⟨a, a + 1, ha⟩
  upper_nonempty := by
    obtain ⟨a, ha⟩ := hF.1 1 one_pos
    exact ⟨a + 1, a, ha⟩
  mem_lower_iff a := by
    constructor
    · rintro ⟨d, had⟩
      obtain ⟨b, c, hab, _, _, hbc⟩ := hF.2.1 a d had
      exact ⟨b, hab, c, hbc⟩
    · rintro ⟨b, hab, d, hbd⟩
      exact ⟨d, mem_of_superset hbd (Set.Ioo_subset_Ioo_left hab.le)⟩
  mem_upper_iff d := by
    constructor
    · rintro ⟨a, had⟩
      obtain ⟨b, c, _, _, hcd, hbc⟩ := hF.2.1 a d had
      exact ⟨c, hcd, b, hbc⟩
    · rintro ⟨c, hcd, a, hac⟩
      exact ⟨a, mem_of_superset hac (Set.Ioo_subset_Ioo_right hcd.le)⟩
  disjoint := by
    rw [Set.disjoint_left]
    rintro x ⟨b, hxb⟩ ⟨a, hax⟩
    obtain ⟨y, hy1, hy2⟩ := hF.isProperFilter (inter_mem hxb hax)
    exact lt_asymm hy1.1 hy2.2
  located a b hab := by
    obtain ⟨c, hc⟩ := hF.1 (b - a) (sub_pos.mpr hab)
    rcases le_or_gt a c with hac | hca
    · exact Or.inl ⟨c + (b - a), mem_of_superset hc (Set.Ioo_subset_Ioo_left hac)⟩
    · refine Or.inr ⟨c, mem_of_superset hc (Set.Ioo_subset_Ioo_right ?_)⟩
      linarith

/-- Bundled `DedekindCut` associated to a `DedekindFilter`. -/
def DedekindFilter.toDedekindCut (F : DedekindFilter) : DedekindCut :=
  F.isDedekindFilter.toDedekindCut

/-- Equivalence between `DedekindCut` and `DedekindFilter`. -/
def dedekindCutEquivFilter : DedekindCut ≃ DedekindFilter where
  toFun := DedekindCut.toDedekindFilter
  invFun := DedekindFilter.toDedekindCut
  left_inv D := by
    ext x
    · simp only [DedekindFilter.toDedekindCut, IsDedekindFilter.toDedekindCut,
        DedekindCut.toDedekindFilter, mem_dedekindLower_iff, DedekindCut.Ioo_mem_toFilter_iff]
      exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ let ⟨b, hb⟩ := D.upper_nonempty; ⟨b, hx, hb⟩⟩
    · simp only [DedekindFilter.toDedekindCut, IsDedekindFilter.toDedekindCut,
        DedekindCut.toDedekindFilter, mem_dedekindUpper_iff, DedekindCut.Ioo_mem_toFilter_iff]
      exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ let ⟨a, ha⟩ := D.lower_nonempty; ⟨a, ha, hx⟩⟩
  right_inv F := by
    ext U
    simp only [DedekindCut.toDedekindFilter, DedekindFilter.toDedekindCut,
      IsDedekindFilter.toDedekindCut, DedekindCut.mem_toFilter_iff,
      mem_dedekindLower_iff, mem_dedekindUpper_iff]
    constructor
    · rintro ⟨a, ⟨b', hab'⟩, b, ⟨a', ha'b⟩, hsub⟩
      refine mem_of_superset (inter_mem hab' ha'b) fun x hx ↦ ?_
      exact hsub ⟨hx.1.1, hx.2.2⟩
    · intro hU
      obtain ⟨a, b, habF, hsub⟩ := F.isDedekindFilter.2.2 hU
      exact ⟨a, ⟨b, habF⟩, b, ⟨a, habF⟩, hsub⟩

@[simp]
theorem mem_dedekindCutEquivFilter_iff {D : DedekindCut} {V : Set ℚ} :
    V ∈ dedekindCutEquivFilter D ↔ ∃ a ∈ D.lower, ∃ b ∈ D.upper, Set.Ioo a b ⊆ V := Iff.rfl

@[simp]
theorem dedekindCutEquivFilter_symm_lower (F : DedekindFilter) :
    (dedekindCutEquivFilter.symm F).lower = {a : ℚ | ∃ b : ℚ, Set.Ioo a b ∈ F} := rfl

@[simp]
theorem dedekindCutEquivFilter_symm_upper (F : DedekindFilter) :
    (dedekindCutEquivFilter.symm F).upper = {b : ℚ | ∃ a : ℚ, Set.Ioo a b ∈ F} := rfl

/-! ### Dedekind filters as regular Cauchy filters on `ℚ` -/

private theorem rat_ball_eq_Ioo (x r : ℚ) :
    Metric.ball x (r : ℝ) = Set.Ioo (x - r) (x + r) := by
  ext y
  rw [Metric.mem_ball, Rat.dist_eq, abs_lt, Set.mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ((x - r : ℚ) : ℝ) < (y : ℝ) := by push_cast; linarith
    have h2' : (y : ℝ) < ((x + r : ℚ) : ℝ) := by push_cast; linarith
    exact ⟨Rat.cast_lt.mp h1', Rat.cast_lt.mp h2'⟩
  · rintro ⟨h1, h2⟩
    have h1' : ((x - r : ℚ) : ℝ) < (y : ℝ) := Rat.cast_lt.mpr h1
    have h2' : (y : ℝ) < ((x + r : ℚ) : ℝ) := Rat.cast_lt.mpr h2
    push_cast at h1' h2'
    exact ⟨by linarith, by linarith⟩

/-- A proper filter `F` on `ℚ` (with its canonical metric cover structure) is a Cauchy filter if and
only if it satisfies `(DE)`. -/
theorem isCauchyFilter_rat_iff_forall_Ioo {F : Filter ℚ} (hF : IsProperFilter F) :
    IsCauchyFilter F ↔ ∀ ε : ℚ, 0 < ε → ∃ a : ℚ, Set.Ioo a (a + ε) ∈ F := by
  rw [isCauchyFilter_ofPseudoMetric_iff_ball hF]
  constructor
  · intro h ε hε
    have hr : (0 : ℝ) < ((ε / 2 : ℚ) : ℝ) := by exact_mod_cast half_pos hε
    obtain ⟨x, hxF⟩ := h ((ε / 2 : ℚ) : ℝ) hr
    rw [rat_ball_eq_Ioo] at hxF
    refine ⟨x - ε / 2, ?_⟩
    have heq : x - ε / 2 + ε = x + ε / 2 := by ring
    rwa [heq]
  · intro h ε hε
    obtain ⟨q, hq0, hqε⟩ := exists_pos_rat_lt hε
    obtain ⟨a, haF⟩ := h q hq0
    refine ⟨a + q / 2, mem_of_superset haF ?_⟩
    have heq1 : a + q / 2 - q / 2 = a := by ring
    have heq2 : a + q / 2 + q / 2 = a + q := by ring
    have hball : Set.Ioo a (a + q) = Metric.ball (a + q / 2) ((q / 2 : ℚ) : ℝ) := by
      rw [rat_ball_eq_Ioo, heq1, heq2]
    rw [hball]
    refine Metric.ball_subset_ball ?_
    have hqhalf : ((q / 2 : ℚ) : ℝ) < (q : ℝ) := by exact_mod_cast half_lt_self hq0
    linarith

/-- If `a < b` and `c < d` in `ℚ`, then `Set.Ioo b c` is rather below `Set.Ioo a d` in the metric
cover space `ℚ`. -/
theorem coverRatherBelow_Ioo_rat {a b c d : ℚ} (hab : a < b) (hcd : c < d) :
    CoverRatherBelow (Set.Ioo b c) (Set.Ioo a d) := by
  let δ : ℚ := min (b - a) (d - c) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hab) (sub_pos.mpr hcd))
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  rw [coverRatherBelow_iff]
  refine PrecoverClosure.of_mem ⟨(δ : ℝ), hδR, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine ⟨Metric.ball x (δ : ℝ), fun hover z hz ↦ ?_, Subset.rfl⟩
  obtain ⟨y, hyball, hyIoo⟩ := hover
  rw [rat_ball_eq_Ioo] at hyball hz
  have hba : 2 * δ ≤ b - a := by
    have hmin : min (b - a) (d - c) ≤ b - a := min_le_left _ _
    dsimp [δ]
    linarith
  have hdc : 2 * δ ≤ d - c := by
    have hmin : min (b - a) (d - c) ≤ d - c := min_le_right _ _
    dsimp [δ]
    linarith
  exact ⟨by linarith [hyball.2, hz.1, hyIoo.1], by linarith [hyball.1, hz.2, hyIoo.2]⟩

private theorem endpoints_mem_coverClosure_Ioo {b c : ℚ} (hbc : b < c) :
    b ∈ coverClosure (Set.Ioo b c) ∧ c ∈ coverClosure (Set.Ioo b c) := by
  have hcl : coverClosure (Set.Ioo b c) = closure (Set.Ioo b c) := by
    rw [coverClosure_eq_closure, CoverSpace.toTopologicalSpace_ofPseudoMetric]
  rw [hcl, Metric.mem_closure_iff, Metric.mem_closure_iff]
  constructor
  · intro ε hε
    obtain ⟨q, hq0, hqε⟩ := exists_pos_rat_lt hε
    let r : ℚ := min q ((c - b) / 2)
    have hr0 : 0 < r := lt_min hq0 (half_pos (sub_pos.mpr hbc))
    have hr1 : r ≤ q := min_le_left _ _
    have hr2 : r ≤ (c - b) / 2 := min_le_right _ _
    refine ⟨b + r, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Rat.dist_eq]
    have hsub : |(b : ℝ) - ((b + r : ℚ) : ℝ)| = (r : ℝ) := by
      push_cast
      rw [show (b : ℝ) - ((b : ℝ) + (r : ℝ)) = -(r : ℝ) by ring, abs_neg,
        abs_of_pos (by exact_mod_cast hr0)]
    have hrq : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr1
    linarith
  · intro ε hε
    obtain ⟨q, hq0, hqε⟩ := exists_pos_rat_lt hε
    let r : ℚ := min q ((c - b) / 2)
    have hr0 : 0 < r := lt_min hq0 (half_pos (sub_pos.mpr hbc))
    have hr1 : r ≤ q := min_le_left _ _
    have hr2 : r ≤ (c - b) / 2 := min_le_right _ _
    refine ⟨c - r, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Rat.dist_eq]
    have hsub : |(c : ℝ) - ((c - r : ℚ) : ℝ)| = (r : ℝ) := by
      push_cast
      rw [show (c : ℝ) - ((c : ℝ) - (r : ℝ)) = (r : ℝ) by ring,
        abs_of_pos (by exact_mod_cast hr0)]
    have hrq : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr1
    linarith

/-- A filter on `ℚ` is a Dedekind filter if and only if it is a regular Cauchy filter with respect
to the Euclidean metric cover structure on `ℚ`. -/
theorem isDedekindFilter_iff_isRegularCauchyFilter {F : Filter ℚ} :
    IsDedekindFilter F ↔ IsRegularCauchyFilter F := by
  constructor
  · intro hF
    have hcauchy : IsCauchyFilter F :=
      (isCauchyFilter_rat_iff_forall_Ioo hF.isProperFilter).mpr hF.1
    refine ⟨hcauchy, fun U hU ↦ ?_⟩
    obtain ⟨a, d, hadF, hadU⟩ := hF.2.2 hU
    obtain ⟨b, c, hab, _, hcd, hbcF⟩ := hF.2.1 a d hadF
    exact ⟨Set.Ioo b c, hbcF, (coverRatherBelow_Ioo_rat hab hcd).mono_right hadU⟩
  · intro hF
    have hDE : ∀ ε : ℚ, 0 < ε → ∃ a : ℚ, Set.Ioo a (a + ε) ∈ F :=
      (isCauchyFilter_rat_iff_forall_Ioo hF.isProperFilter).mp hF.isCauchyFilter
    let F' : Filter ℚ :=
      { sets := {U : Set ℚ | ∃ a b : ℚ, Set.Ioo a b ∈ F ∧ Set.Ioo a b ⊆ U}
        univ_sets :=
          let ⟨a, ha⟩ := hDE 1 one_pos
          ⟨a, a + 1, ha, subset_univ _⟩
        sets_of_superset := fun ⟨a, b, habF, hsub⟩ hUV ↦ ⟨a, b, habF, hsub.trans hUV⟩
        inter_sets := by
          rintro U₁ U₂ ⟨a₁, b₁, h₁, hsub₁⟩ ⟨a₂, b₂, h₂, hsub₂⟩
          refine ⟨max a₁ a₂, min b₁ b₂, ?_, ?_⟩
          · refine mem_of_superset (inter_mem h₁ h₂) ?_
            rintro x ⟨hx₁, hx₂⟩
            exact ⟨max_lt hx₁.1 hx₂.1, lt_min hx₁.2 hx₂.2⟩
          · rintro x ⟨hx₁, hx₂⟩
            exact ⟨hsub₁ ⟨lt_of_le_of_lt (le_max_left _ _) hx₁,
                lt_of_lt_of_le hx₂ (min_le_left _ _)⟩,
              hsub₂ ⟨lt_of_le_of_lt (le_max_right _ _) hx₁,
                lt_of_lt_of_le hx₂ (min_le_right _ _)⟩⟩ }
    have hF'sub : F'.sets ⊆ F.sets := fun _ ⟨_, _, habF, hsub⟩ ↦ mem_of_superset habF hsub
    have hF'cauchy : IsCauchyFilter F' :=
      (isCauchyFilter_rat_iff_forall_Ioo (hF.isProperFilter.mono_sets hF'sub)).mpr fun ε hε ↦
        let ⟨a, ha⟩ := hDE ε hε
        ⟨a, a, a + ε, ha, Subset.rfl⟩
    have hDT : ∀ ⦃U : Set ℚ⦄, U ∈ F → ∃ a b : ℚ, Set.Ioo a b ∈ F ∧ Set.Ioo a b ⊆ U :=
      hF.sets_subset_of_cauchyFilterEquiv (cauchyFilterEquiv_of_sets_subset_right hF'cauchy hF'sub)
    refine ⟨hDE, fun a d had ↦ ?_, hDT⟩
    obtain ⟨U, hUF, hUrb⟩ := hF.exists_coverRatherBelow had
    obtain ⟨b, c, hbcF, hbcU⟩ := hDT hUF
    obtain ⟨x, hxbc⟩ := hF.isProperFilter hbcF
    have hbc : b < c := hxbc.1.trans hxbc.2
    have hclsub : coverClosure (Set.Ioo b c) ⊆ Set.Ioo a d :=
      (hUrb.mono_left hbcU).coverClosure_subset
    obtain ⟨hbcl, hccl⟩ := endpoints_mem_coverClosure_Ioo hbc
    exact ⟨b, c, (hclsub hbcl).1, hbc, (hclsub hccl).2, hbcF⟩

/-- Equivalence between bundled `DedekindFilter` and `RegularCauchyFilter ℚ`. -/
def dedekindFilterEquivRegularCauchyFilter : DedekindFilter ≃ RegularCauchyFilter ℚ where
  toFun F := ⟨F.toFilter, isDedekindFilter_iff_isRegularCauchyFilter.mp F.isDedekindFilter⟩
  invFun F := ⟨F.toFilter, isDedekindFilter_iff_isRegularCauchyFilter.mpr F.isRegularCauchyFilter⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem toFilter_dedekindFilterEquivRegularCauchyFilter (F : DedekindFilter) :
    (dedekindFilterEquivRegularCauchyFilter F).toFilter = F.toFilter := rfl

@[simp]
theorem toFilter_dedekindFilterEquivRegularCauchyFilter_symm (F : RegularCauchyFilter ℚ) :
    (dedekindFilterEquivRegularCauchyFilter.symm F).toFilter = F.toFilter := rfl

/-- Equivalence between `DedekindCut` and `RegularCauchyFilter ℚ`. -/
def dedekindCutEquivRegularCauchyFilter : DedekindCut ≃ RegularCauchyFilter ℚ :=
  dedekindCutEquivFilter.trans dedekindFilterEquivRegularCauchyFilter

@[simp]
theorem mem_dedekindCutEquivRegularCauchyFilter_iff {D : DedekindCut} {V : Set ℚ} :
    V ∈ dedekindCutEquivRegularCauchyFilter D ↔
      ∃ a ∈ D.lower, ∃ b ∈ D.upper, Set.Ioo a b ⊆ V := Iff.rfl

@[simp]
theorem dedekindCutEquivRegularCauchyFilter_symm_lower (F : RegularCauchyFilter ℚ) :
    (dedekindCutEquivRegularCauchyFilter.symm F).lower = {a : ℚ | ∃ b : ℚ, Set.Ioo a b ∈ F} := rfl

@[simp]
theorem dedekindCutEquivRegularCauchyFilter_symm_upper (F : RegularCauchyFilter ℚ) :
    (dedekindCutEquivRegularCauchyFilter.symm F).upper = {b : ℚ | ∃ a : ℚ, Set.Ioo a b ∈ F} := rfl

/-! ### Equivalence between Dedekind cuts (and regular Cauchy filters on `ℚ`) and `ℝ` -/

/-- Canonical Dedekind cut associated to a real number `x : ℝ`, with lower cut `{q : ℚ | q < x}`
and upper cut `{q : ℚ | x < q}`. -/
def DedekindCut.ofReal (x : ℝ) : DedekindCut where
  lower := {q : ℚ | (q : ℝ) < x}
  upper := {q : ℚ | x < (q : ℝ)}
  lower_nonempty := exists_rat_lt x
  upper_nonempty := exists_rat_gt x
  mem_lower_iff a := by
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro ha
      obtain ⟨b, hab, hbx⟩ := exists_rat_btwn ha
      exact ⟨b, Rat.cast_lt.mp hab, hbx⟩
    · rintro ⟨b, hab, hbx⟩
      exact (Rat.cast_lt.mpr hab).trans hbx
  mem_upper_iff a := by
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro ha
      obtain ⟨b, hxb, hba⟩ := exists_rat_btwn ha
      exact ⟨b, Rat.cast_lt.mp hba, hxb⟩
    · rintro ⟨b, hba, hxb⟩
      exact hxb.trans (Rat.cast_lt.mpr hba)
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (Set.mem_ofPred_eq.mp h1)
    (Set.mem_ofPred_eq.mp h2)
  located a b hab := by
    simp only [Set.mem_ofPred_eq]
    have hab' : (a : ℝ) < (b : ℝ) := Rat.cast_lt.mpr hab
    rcases lt_or_ge (a : ℝ) x with hax | hxa
    · exact Or.inl hax
    · exact Or.inr (lt_of_le_of_lt hxa hab')

@[simp]
theorem DedekindCut.mem_ofReal_lower_iff {x : ℝ} {q : ℚ} :
    q ∈ (DedekindCut.ofReal x).lower ↔ (q : ℝ) < x := by
  simp [DedekindCut.ofReal]

@[simp]
theorem DedekindCut.mem_ofReal_upper_iff {x : ℝ} {q : ℚ} :
    q ∈ (DedekindCut.ofReal x).upper ↔ x < (q : ℝ) := by
  simp [DedekindCut.ofReal]

/-- Real number associated to a `DedekindCut`, defined as the supremum in `ℝ` of its lower cut. -/
noncomputable def DedekindCut.toReal (D : DedekindCut) : ℝ :=
  sSup ((fun q : ℚ ↦ (q : ℝ)) '' D.lower)

private theorem DedekindCut.bddAbove_cast_lower (D : DedekindCut) :
    BddAbove ((fun q : ℚ ↦ (q : ℝ)) '' D.lower) := by
  obtain ⟨u, hu⟩ := D.upper_nonempty
  refine ⟨(u : ℝ), ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact Rat.cast_le.mpr (D.lt_of_mem_lower_mem_upper ha hu).le

@[simp]
theorem DedekindCut.cast_lt_toReal_iff {D : DedekindCut} {q : ℚ} :
    (q : ℝ) < D.toReal ↔ q ∈ D.lower := by
  constructor
  · intro h
    obtain ⟨_, ⟨a, ha, rfl⟩, hqa⟩ :=
      (lt_csSup_iff D.bddAbove_cast_lower (D.lower_nonempty.image _)).mp h
    exact D.lower_mono_lt (Rat.cast_lt.mp hqa) ha
  · intro hq
    obtain ⟨b, hqb, hb⟩ := (D.mem_lower_iff q).mp hq
    exact lt_of_lt_of_le (Rat.cast_lt.mpr hqb)
      (le_csSup D.bddAbove_cast_lower ⟨b, hb, rfl⟩)

@[simp]
theorem DedekindCut.toReal_lt_cast_iff {D : DedekindCut} {q : ℚ} :
    D.toReal < (q : ℝ) ↔ q ∈ D.upper := by
  constructor
  · intro h
    obtain ⟨r, hdr, hrq⟩ := exists_rat_btwn h
    rcases D.located (Rat.cast_lt.mp hrq) with hrL | hqU
    · exact False.elim (lt_asymm hdr (D.cast_lt_toReal_iff.mpr hrL))
    · exact hqU
  · intro hq
    obtain ⟨c, hcq, hc⟩ := (D.mem_upper_iff q).mp hq
    have hle : D.toReal ≤ (c : ℝ) := by
      refine csSup_le (D.lower_nonempty.image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      exact Rat.cast_le.mpr (D.lt_of_mem_lower_mem_upper ha hc).le
    exact lt_of_le_of_lt hle (Rat.cast_lt.mpr hcq)

/-- Equivalence between `DedekindCut` and `ℝ`, sending `x : ℝ` in the inverse direction to
`({q : ℚ | (q : ℝ) < x}, {q : ℚ | x < (q : ℝ)})`. -/
noncomputable def dedekindCutEquivReal : DedekindCut ≃ ℝ where
  toFun := DedekindCut.toReal
  invFun := DedekindCut.ofReal
  left_inv D := by
    ext q
    · rw [DedekindCut.mem_ofReal_lower_iff, D.cast_lt_toReal_iff]
    · rw [DedekindCut.mem_ofReal_upper_iff, D.toReal_lt_cast_iff]
  right_inv x := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
      have hq : q ∈ (DedekindCut.ofReal x).lower := DedekindCut.mem_ofReal_lower_iff.mpr h2
      exact lt_asymm h1 ((DedekindCut.ofReal x).cast_lt_toReal_iff.mpr hq)
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hgt
      have hq : q ∈ (DedekindCut.ofReal x).upper := DedekindCut.mem_ofReal_upper_iff.mpr h1
      exact lt_asymm h2 ((DedekindCut.ofReal x).toReal_lt_cast_iff.mpr hq)

@[simp]
theorem dedekindCutEquivReal_apply (D : DedekindCut) :
    dedekindCutEquivReal D = D.toReal := rfl

@[simp]
theorem dedekindCutEquivReal_symm_apply (x : ℝ) :
    dedekindCutEquivReal.symm x = DedekindCut.ofReal x := rfl

/-- Equivalence between bundled regular Cauchy filters on `ℚ` and real numbers `ℝ`. -/
noncomputable def regularCauchyFilterRatEquivReal : RegularCauchyFilter ℚ ≃ ℝ :=
  dedekindCutEquivRegularCauchyFilter.symm.trans dedekindCutEquivReal

end Papers.arxiv_2412_20835
