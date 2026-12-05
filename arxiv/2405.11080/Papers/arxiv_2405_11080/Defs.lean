module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram Bogart, Seyed Amin Seyed Fakhari,
   "Unboundedness of irreducible decompositions of numerical semigroups", arXiv:2405.11080,
   https://arxiv.org/abs/2405.11080, DOI: https://doi.org/10.1080/00927872.2024.2409325.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
public import PaperLib.NumberTheory.NumericalSemigroup.IrreducibleDecomp

/-!
# Introductory Invariants, Rosales–Branco Tuple Bounds, and Low-Multiplicity Semigroup Definitions

This module formalizes the introductory invariants of numerical semigroups, the odd/even
gap-reflection characterizations of symmetry and pseudo-symmetry, the indexed tuple formulation of
the Rosales–Branco decomposition bounds, and the definition and basic invariants of the first
family `S_{k,n} = ⟨k, n, n + 1, …, n + k - 1⟩` from Tristram Bogart and Seyed Amin Seyed Fakhari,
*Unboundedness of irreducible decompositions of numerical semigroups* (`arXiv:2405.11080v1`,
Sections 1 and 2), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.11080».isLeast_minimalGenerators_setOf_closure_eq`,
  `Papers.«arxiv-2405.11080».isLeast_minimalGenerators_numericalMultiplicity`,
  `Papers.«arxiv-2405.11080».numericalMultiplicity_le_numericalFrobenius_add_one`: unique minimal
  generating set, multiplicity as least minimal generator, and sharp upper bound `F(S) + 1`.
- `Papers.«arxiv-2405.11080».isSymmetricNumerical_iff_odd_numericalFrobenius`,
  `Papers.«arxiv-2405.11080».isIrreducibleNumerical_iff_symmetric_or_pseudoSymmetric`: odd
  gap-reflection characterization of symmetry and equivalence between irreducibility and being
  symmetric or pseudo-symmetric.
- `Papers.«arxiv-2405.11080».rosalesBrancoTupleBound`,
  `Papers.«arxiv-2405.11080».exists_isIrreducibleDecomp_card_le_of_range_bigPseudoFrobenius`,
  `Papers.«arxiv-2405.11080».rosalesBrancoTupleBound_eq_rosalesBrancoLowerBound`,
  `Papers.«arxiv-2405.11080».rosalesBrancoTupleBound_le_card_of_isIrreducibleDecomp`: indexed tuple
  formulation of the Rosales–Branco upper and lower bounds on irreducible decompositions.
- `Papers.«arxiv-2405.11080».lowMultSemigroup`,
  `Papers.«arxiv-2405.11080».lowMultSemigroup_eq_closure_Icc`,
  `Papers.«arxiv-2405.11080».mem_lowMultSemigroup_iff`,
  `Papers.«arxiv-2405.11080».isNumericalSemigroup_lowMultSemigroup`,
  `Papers.«arxiv-2405.11080».numericalFrobenius_lowMultSemigroup`,
  `Papers.«arxiv-2405.11080».numericalMultiplicity_lowMultSemigroup`,
  `Papers.«arxiv-2405.11080».isLeast_prime_dvd_iff_eq_minFac`: definition, closed-interval
  generator presentation, membership, Frobenius number, multiplicity, and smallest-prime-divisor
  characterization for `S_{k,n}`.

## Source correspondence

Source file: `main.tex` (`arXiv:2405.11080v1`).

- `\label{sec:intro}` (lines 251–257):
  `isLeast_minimalGenerators_setOf_closure_eq`,
  `isLeast_minimalGenerators_numericalMultiplicity`,
  `numericalMultiplicity_le_numericalFrobenius_add_one`.
- `\label{sec:constructions}` (line 261):
  `isSymmetricNumerical_iff_odd_numericalFrobenius`,
  `isIrreducibleNumerical_iff_symmetric_or_pseudoSymmetric`.
- `\label{bounds}` (lines 265–271):
  `rosalesBrancoTupleBound`, `rosalesBrancoTupleBound_def`,
  `exists_isIrreducibleDecomp_card_le_of_range_bigPseudoFrobenius`,
  `rosalesBrancoTupleBound_eq_rosalesBrancoLowerBound`,
  `rosalesBrancoTupleBound_le_card_of_isIrreducibleDecomp`.
- `\label{thm:lowmultiplicity}` (lines 275–281, semigroup definition and invariants):
  `lowMultSemigroup`, `lowMultSemigroup_def`, `lowMultSemigroup_eq_closure_Icc`,
  `lowMultSemigroup_eq_closure_image`, `mem_lowMultSemigroup_iff`,
  `isNumericalSemigroup_lowMultSemigroup`, `numericalFrobenius_lowMultSemigroup_le`,
  `numericalFrobenius_lowMultSemigroup`, `numericalMultiplicity_lowMultSemigroup`,
  `isLeast_prime_dvd_iff_eq_minFac`.
-/

public section

namespace Papers.arxiv_2405_11080

open AddSubmonoid

/-! ### Section 1 and Section 2 preliminaries -/

section Preliminaries

/-- For every additive submonoid `S : AddSubmonoid ℕ`, `S.minimalGenerators` is the unique
inclusion-least generating set of `S`. -/
theorem isLeast_minimalGenerators_setOf_closure_eq (S : AddSubmonoid ℕ) :
    IsLeast {A : Set ℕ | AddSubmonoid.closure A = S} S.minimalGenerators :=
  ⟨S.closure_minimalGenerators, fun _ hA ↦ minimalGenerators_subset_of_closure_eq hA⟩

/-- The multiplicity `S.numericalMultiplicity` of a numerical semigroup `S` is the smallest
element of its unique minimal generating set `S.minimalGenerators`. -/
theorem isLeast_minimalGenerators_numericalMultiplicity {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    IsLeast S.minimalGenerators S.numericalMultiplicity := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
    refine ⟨numericalMultiplicity_mem hS, numericalMultiplicity_pos hS,
      fun a ha _ _ hapos hbpos hab ↦ ?_⟩
    have hle := numericalMultiplicity_le ha hapos
    omega
  · rw [mem_minimalGenerators_iff, isMinimalGenerator_iff] at hx
    exact numericalMultiplicity_le hx.1 hx.2.1

/-- For any proper numerical semigroup `S ≠ ⊤`, its multiplicity is bounded above by
`S.numericalFrobenius + 1`. -/
theorem numericalMultiplicity_le_numericalFrobenius_add_one {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    (S.numericalMultiplicity : ℤ) ≤ S.numericalFrobenius + 1 := by
  have hc_pos : 0 < S.numericalConductor := numericalConductor_pos hS hne
  have hc_mem : S.numericalConductor ∈ S := mem_of_numericalConductor_le hS le_rfl
  have hle : S.numericalMultiplicity ≤ S.numericalConductor :=
    numericalMultiplicity_le hc_mem hc_pos
  have hf1 := numericalFrobenius_add_one S
  omega

/-- A numerical semigroup `S` is symmetric if and only if `F(S)` is odd and every gap `x ∉ S`
satisfies `F(S) - x ∈ S`. -/
theorem isSymmetricNumerical_iff_odd_numericalFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    S.IsSymmetricNumerical ↔
      Odd S.numericalFrobenius ∧
        ∀ x : ℕ, x ∉ S → ∃ s ∈ S, (s : ℤ) = S.numericalFrobenius - x := by
  rw [isSymmetricNumerical_iff,
    numericalConductor_eq_two_mul_numericalGenus_iff_odd_numericalFrobenius hS]
  exact and_iff_right hS

/-- A numerical semigroup is irreducible if and only if it is either symmetric or
pseudo-symmetric. -/
theorem isIrreducibleNumerical_iff_symmetric_or_pseudoSymmetric {S : AddSubmonoid ℕ} :
    S.IsIrreducibleNumerical ↔ S.IsSymmetricNumerical ∨ S.IsPseudoSymmetricNumerical := by
  rw [isIrreducibleNumerical_iff_conductor_genus, isSymmetricNumerical_iff,
    isPseudoSymmetricNumerical_iff]
  exact and_or_left

end Preliminaries

/-! ### Indexed tuple form of the Rosales–Branco bounds -/

section RosalesBrancoTupleBounds

/-- Minimum cardinality `min { #{b_1, …, b_m} | (b_1, …, b_m) ∈ ξ_S(a_1) × ⋯ × ξ_S(a_m) }` for an
indexed tuple `a : Fin m → ℕ`. -/
noncomputable def rosalesBrancoTupleBound (S : AddSubmonoid ℕ) {m : ℕ} (a : Fin m → ℕ) : ℕ :=
  sInf {r : ℕ | ∃ b : Fin m → ℕ,
    (∀ i, b i ∈ S.irredFrobeniusCandidates (a i)) ∧ (Finset.univ.image b).card = r}

/-- Exact defining formula for `rosalesBrancoTupleBound`. -/
theorem rosalesBrancoTupleBound_def (S : AddSubmonoid ℕ) {m : ℕ} (a : Fin m → ℕ) :
    rosalesBrancoTupleBound S a =
      sInf {r : ℕ | ∃ b : Fin m → ℕ,
        (∀ i, b i ∈ S.irredFrobeniusCandidates (a i)) ∧ (Finset.univ.image b).card = r} := by rfl

/-- If the big pseudo-Frobenius set `S.bigPseudoFrobenius` of a numerical semigroup `S` is
enumerated by `a : Fin m → ℕ`, then `S` admits a finite irreducible decomposition with at most `m`
components. -/
theorem exists_isIrreducibleDecomp_card_le_of_range_bigPseudoFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {m : ℕ} {a : Fin m → ℕ}
    (ha : Set.range a = S.bigPseudoFrobenius) :
    ∃ ℱ : Finset (AddSubmonoid ℕ), S.IsIrreducibleDecomp ℱ ∧ ℱ.card ≤ m := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isIrreducibleDecomp_card_le_bigPseudoFrobenius hS
  have hrange : Set.range a = ((Finset.univ.image a : Finset ℕ) : Set ℕ) := by simp
  have hle_m : S.bigPseudoFrobenius.ncard ≤ m := by
    rw [← ha, hrange, Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp)
  exact ⟨ℱ, hℱ, hcard.trans hle_m⟩

/-- When `Set.range a = S.bigPseudoFrobenius` for `a : Fin m → ℕ`, the tuple minimum
`rosalesBrancoTupleBound S a` equals `S.rosalesBrancoLowerBound`. -/
theorem rosalesBrancoTupleBound_eq_rosalesBrancoLowerBound {S : AddSubmonoid ℕ} {m : ℕ}
    {a : Fin m → ℕ} (ha : Set.range a = S.bigPseudoFrobenius) :
    rosalesBrancoTupleBound S a = S.rosalesBrancoLowerBound := by
  rw [rosalesBrancoTupleBound_def]
  let T : Set ℕ := {r : ℕ | ∃ b : Fin m → ℕ,
    (∀ i, b i ∈ S.irredFrobeniusCandidates (a i)) ∧ (Finset.univ.image b).card = r}
  have hne : T.Nonempty := by
    refine ⟨(Finset.univ.image a).card, a, fun i ↦ ?_, rfl⟩
    have hai : a i ∈ S.bigPseudoFrobenius := ha ▸ Set.mem_range_self i
    exact self_mem_irredFrobeniusCandidates
      ((mem_numericalGaps S).mp (bigPseudoFrobenius_subset_numericalGaps S hai))
  apply le_antisymm
  · rw [le_rosalesBrancoLowerBound_iff]
    intro f hf
    let b : Fin m → ℕ := fun i ↦ f ⟨a i, ha ▸ Set.mem_range_self i⟩
    have hb_cand : ∀ i, b i ∈ S.irredFrobeniusCandidates (a i) :=
      fun i ↦ hf ⟨a i, ha ▸ Set.mem_range_self i⟩
    have hEq_range : ((Finset.univ.image b : Finset ℕ) : Set ℕ) = Set.range f := by
      ext y
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨⟨a i, ha ▸ Set.mem_range_self i⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        have hx : x.1 ∈ Set.range a := ha.symm ▸ x.2
        obtain ⟨i, hi⟩ := hx
        refine ⟨i, ?_⟩
        dsimp only [b]
        congr 1
        exact Subtype.ext hi
    have hcard : (Finset.univ.image b).card = (Set.range f).ncard := by
      rw [← hEq_range, Set.ncard_coe_finset]
    exact hcard ▸ Nat.sInf_le (s := T) ⟨b, hb_cand, rfl⟩
  · obtain ⟨b, hb, hcard⟩ := Nat.sInf_mem hne
    have hex : ∀ x : S.bigPseudoFrobenius, ∃ i : Fin m, a i = x.1 := fun x ↦ by
      simpa only [← ha, Set.mem_range] using x.2
    let idx : S.bigPseudoFrobenius → Fin m := fun x ↦ (hex x).choose
    have hidx : ∀ x : S.bigPseudoFrobenius, a (idx x) = x.1 := fun x ↦ (hex x).choose_spec
    let f : S.bigPseudoFrobenius → ℕ := fun x ↦ b (idx x)
    have hf : ∀ x : S.bigPseudoFrobenius, f x ∈ S.irredFrobeniusCandidates x.1 := fun x ↦ by
      simpa only [f, ← hidx x] using hb (idx x)
    have hsub : Set.range f ⊆ ((Finset.univ.image b : Finset ℕ) : Set ℕ) := by
      rintro _ ⟨x, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem b (Finset.mem_univ _))
    calc S.rosalesBrancoLowerBound
        ≤ (Set.range f).ncard := rosalesBrancoLowerBound_le_ncard f hf
      _ ≤ ((Finset.univ.image b : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.univ.image b).card := Set.ncard_coe_finset _
      _ = sInf T := hcard

/-- If `Set.range a = S.bigPseudoFrobenius` for a numerical semigroup `S`, then every finite
irreducible decomposition `ℱ` of `S` has at least `rosalesBrancoTupleBound S a` components. -/
theorem rosalesBrancoTupleBound_le_card_of_isIrreducibleDecomp {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {m : ℕ} {a : Fin m → ℕ}
    (ha : Set.range a = S.bigPseudoFrobenius) {ℱ : Finset (AddSubmonoid ℕ)}
    (hℱ : S.IsIrreducibleDecomp ℱ) :
    rosalesBrancoTupleBound S a ≤ ℱ.card := by
  rw [rosalesBrancoTupleBound_eq_rosalesBrancoLowerBound ha]
  exact rosalesBrancoLowerBound_le_card_of_isIrreducibleDecomp hS hℱ

end RosalesBrancoTupleBounds

/-! ### First construction `S_{k,n}` and basic invariants -/

section LowMultConstruction

/-- The additive submonoid `S_{k,n} = ⟨k, n, n + 1, …, n + k - 1⟩` generated by `k` together with
the `k` consecutive integers `[n, n + k)`. -/
def lowMultSemigroup (k n : ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure (insert k (Set.Ico n (n + k)))

/-- Exact defining formula for `lowMultSemigroup`. -/
theorem lowMultSemigroup_def (k n : ℕ) :
    lowMultSemigroup k n = AddSubmonoid.closure (insert k (Set.Ico n (n + k))) := by rfl

/-- Closed-interval generator presentation `S_{k,n} = ⟨k, n, n + 1, …, n + k - 1⟩` for `1 ≤ k`. -/
theorem lowMultSemigroup_eq_closure_Icc {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    lowMultSemigroup k n = AddSubmonoid.closure (insert k (Set.Icc n (n + k - 1))) := by
  rw [lowMultSemigroup_def]
  congr 2
  ext x
  simp only [Set.mem_Ico, Set.mem_Icc]
  omega

/-- Indexed-generator presentation `S_{k,n} = ⟨k, {n + j | j < k}⟩`. -/
theorem lowMultSemigroup_eq_closure_image (k n : ℕ) :
    lowMultSemigroup k n =
      AddSubmonoid.closure (insert k ((fun j ↦ n + j) '' Set.Iio k)) := by
  rw [lowMultSemigroup_def]
  congr 2
  ext x
  simp only [Set.mem_Ico, Set.mem_image, Set.mem_Iio]
  exact ⟨fun hx ↦ ⟨x - n, by omega, by omega⟩, fun ⟨j, hj, hxj⟩ ↦ ⟨by omega, by omega⟩⟩

/-- For `0 < k`, an integer `m : ℕ` lies in `lowMultSemigroup k n` iff `k ∣ m` or `n ≤ m`. -/
@[simp, grind =]
theorem mem_lowMultSemigroup_iff {k n m : ℕ} (hk : 0 < k) :
    m ∈ lowMultSemigroup k n ↔ k ∣ m ∨ n ≤ m := by
  rw [lowMultSemigroup_def]
  constructor
  · intro hm
    refine AddSubmonoid.closure_induction (motive := fun x _ ↦ k ∣ x ∨ n ≤ x) ?_
      (Or.inl (dvd_zero k)) ?_ hm
    · rintro x (hEq | hx)
      · rw [hEq]
        exact Or.inl (dvd_refl k)
      · exact Or.inr hx.1
    · rintro a b _ _ (ha | ha) (hb | hb)
      · exact Or.inl (dvd_add ha hb)
      all_goals exact Or.inr (by omega)
  · rintro (⟨q, rfl⟩ | hnm)
    · have hk_mem : k ∈ AddSubmonoid.closure (insert k (Set.Ico n (n + k))) :=
        AddSubmonoid.subset_closure (Set.mem_insert k _)
      simpa only [smul_eq_mul, mul_comm] using nsmul_mem hk_mem q
    · let q := (m - n) / k
      let r := (m - n) % k
      have hr : r < k := Nat.mod_lt (m - n) hk
      have hdiv : k * q + r = m - n := Nat.div_add_mod (m - n) k
      have hqk_mem : k * q ∈ AddSubmonoid.closure (insert k (Set.Ico n (n + k))) := by
        simpa only [smul_eq_mul, mul_comm] using
          nsmul_mem (AddSubmonoid.subset_closure (Set.mem_insert k _)) q
      have hnr_mem : n + r ∈ AddSubmonoid.closure (insert k (Set.Ico n (n + k))) :=
        AddSubmonoid.subset_closure (Set.mem_insert_of_mem k ⟨by omega, by omega⟩)
      have hsum : k * q + (n + r) = m := by omega
      exact hsum ▸ add_mem hqk_mem hnr_mem

/-- For every `k ≥ 2` and `n : ℕ`, `lowMultSemigroup k n` is a numerical semigroup. -/
theorem isNumericalSemigroup_lowMultSemigroup {k n : ℕ} (hk : 2 ≤ k) :
    (lowMultSemigroup k n).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨n, fun _ hm ↦ (mem_lowMultSemigroup_iff (by omega)).mpr (Or.inr hm)⟩

/-- For `k ≥ 2` and `1 ≤ n`, the Frobenius number of `lowMultSemigroup k n` is at most `n - 1`. -/
theorem numericalFrobenius_lowMultSemigroup_le {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (lowMultSemigroup k n).numericalFrobenius ≤ ((n - 1 : ℕ) : ℤ) := by
  have hcond : (lowMultSemigroup k n).numericalConductor ≤ n :=
    (numericalConductor_le_iff (isNumericalSemigroup_lowMultSemigroup hk)).mpr fun _ hm ↦
      (mem_lowMultSemigroup_iff (by omega)).mpr (Or.inr hm)
  have hf1 := numericalFrobenius_add_one (lowMultSemigroup k n)
  omega

/-- For `k ≥ 2` and `n ≥ k ^ 2 - 1` with `¬ k ∣ n - 1`, the Frobenius number of
`lowMultSemigroup k n` is `n - 1`. -/
theorem numericalFrobenius_lowMultSemigroup {k n : ℕ} (hk : 2 ≤ k) (hn : k ^ 2 - 1 ≤ n)
    (hndvd : ¬ k ∣ n - 1) :
    (lowMultSemigroup k n).numericalFrobenius = ((n - 1 : ℕ) : ℤ) := by
  have hn1 : 1 ≤ n := by
    have hk2 : 4 ≤ k ^ 2 := by nlinarith
    omega
  rw [numericalFrobenius_eq_natCast_iff]
  refine ⟨?_, fun m hm ↦ (mem_lowMultSemigroup_iff (by omega)).mpr (Or.inr (by omega))⟩
  rw [mem_lowMultSemigroup_iff (by omega)]
  rintro (hdvd | hle)
  · exact hndvd hdvd
  · omega

/-- For `k ≥ 2` and `n ≥ k ^ 2 - 1`, the multiplicity of `lowMultSemigroup k n` is `k`. -/
theorem numericalMultiplicity_lowMultSemigroup {k n : ℕ} (hk : 2 ≤ k) (hn : k ^ 2 - 1 ≤ n) :
    (lowMultSemigroup k n).numericalMultiplicity = k := by
  have hkn : k ≤ n := by
    have hk2 : k + 1 ≤ k ^ 2 := by nlinarith
    omega
  have hS := isNumericalSemigroup_lowMultSemigroup (n := n) hk
  apply le_antisymm
  · exact numericalMultiplicity_le
      ((mem_lowMultSemigroup_iff (by omega)).mpr (Or.inl (dvd_refl k))) (by omega)
  · have hm_mem := numericalMultiplicity_mem hS
    have hm_pos := numericalMultiplicity_pos hS
    rcases (mem_lowMultSemigroup_iff (by omega)).mp hm_mem with hdvd | hnm
    · exact Nat.le_of_dvd hm_pos hdvd
    · exact hkn.trans hnm

/-- For `k ≥ 2`, `d` is the smallest prime divisor of `k` if and only if `d = k.minFac`. -/
theorem isLeast_prime_dvd_iff_eq_minFac {k d : ℕ} (hk : 2 ≤ k) :
    IsLeast {p : ℕ | p.Prime ∧ p ∣ k} d ↔ d = k.minFac := by
  have hmin : IsLeast {p : ℕ | p.Prime ∧ p ∣ k} k.minFac :=
    ⟨⟨Nat.minFac_prime (by omega), Nat.minFac_dvd k⟩,
      fun _ hp ↦ Nat.minFac_le_of_dvd hp.1.two_le hp.2⟩
  exact ⟨fun hd ↦ hd.unique hmin, fun hEq ↦ hEq ▸ hmin⟩

end LowMultConstruction

end Papers.arxiv_2405_11080
