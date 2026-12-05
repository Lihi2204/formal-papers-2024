module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: PAVOL KEBIS, FLORIAN LUCA, JOEL OUAKNINE,
   ANDREW SCOONES, JAMES WORRELL, "Transcendence for Pisot morphic words over an algebraic
   base", arXiv:2405.05279, https://arxiv.org/abs/2405.05279, DOI:
   https://doi.org/10.1017/etds.2026.10324. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.FibonacciWord
public import PaperLib.Combinatorics.Words.InfiniteWord

/-!
# Echoing and Strongly Echoing Infinite Words

Formalization of the discrete-interval infrastructure, the definitions of echoing and strongly
echoing infinite words, the theorem under standard Lean axioms that every eventually periodic word
is echoing, and the proof that the infinite Fibonacci word is strongly echoing (uniformly at every
shift scale).

## Main declarations

* `IsNatInterval`, `IsNatInterval.nonempty`, `isNatInterval_iff_nonempty_and_ordConnected`,
  `IsNatInterval.card_eq_max_sub_min_add_one`: characterization and cardinality of nonempty
  discrete intervals `Finset.Icc a b` in `ℕ`.
* `NatIntervalLt`, `NatIntervalLt.disjoint`, `NatIntervalLt.trans`, `natIntervalLt_iff_max_lt_min`:
  strict ordering `I < J` on finite sets of natural numbers and chain monotonicity lemmas.
* `natSetDist`, `natSetDist_comm`, `natSetDist_eq_min_sub_max`: minimum distance between two
  nonempty finite sets of natural numbers.
* `finsetDensity`, `max'_biUnion_Icc_le_of_finsetDensity_le_half`: density `|S| / max(S)` and
  the interval-counting upper bound under density at most `1 / 2`.
* `IsEchoing`, `IsEchoing.comp`, `isEchoing_comp_iff`: echoing infinite words over an arbitrary
  alphabet `α`.
* `IsStronglyEchoing`, `IsStronglyEchoingUniform`, `IsStronglyEchoingUniform.isStronglyEchoing`,
  `IsStronglyEchoing.isEchoing`: strongly echoing words over `Fin b` with two-sided gap bounds
  and the algebraic base-`β` non-vanishing condition.
* `isEchoing_of_isEventuallyPeriodicOneSided`, `isEchoing_const`, `not_isEchoing_id`,
  `not_isStronglyEchoing_const`: closure of `IsEchoing` under eventual periodicity and
  non-degeneracy witnesses.
* `fibonacciFinWord`, `isStronglyEchoingUniform_fibonacciFinWord`,
  `isStronglyEchoing_fibonacciFinWord`, `isEchoing_fibonacciFinWord`: proof that the infinite
  Fibonacci word on `Fin 2` is uniformly strongly echoing.

## Source correspondence

Corresponds to `CobhamPisotarXiv.tex` (`arXiv:2405.05279`):
* `\label{sec:fib}` (lines 418–458): `fibonacciFinWord`,
  `isStronglyEchoingUniform_fibonacciFinWord`, `isStronglyEchoing_fibonacciFinWord`,
  `isEchoing_fibonacciFinWord`.
* `\label{sec:echoing}` (lines 501–515): `IsNatInterval`, `NatIntervalLt`, `natSetDist`,
  `finsetDensity`, `max'_biUnion_Icc_le_of_finsetDensity_le_half`.
* `\label{def:echoing}` (lines 517–537): `IsEchoing`, `isEchoing_of_isEventuallyPeriodicOneSided`.
* `\label{def:echoing2}` (lines 1091–1116): `IsStronglyEchoing`, `IsStronglyEchoingUniform`,
  `IsStronglyEchoingUniform.isStronglyEchoing`, `IsStronglyEchoing.isEchoing`.

## Formalization Notes

* Statement discrepancy (`\label{def:echoing2}`, `CobhamPisotarXiv.tex:1112`): the stated
  definition writes `for all n ∈ ℕ` in the Non-Vanishing condition (`IsStronglyEchoingUniform`),
  whereas the authors' own proofs (`CobhamPisotarXiv.tex:1148`, `1705`) state and prove the
  infinitely-often formulation `∃ᶠ n in Filter.atTop` (`IsStronglyEchoing`), and on the Tribonacci
  balanced-pair construction every mismatch tile vanishes at `n ∈ {2, 3, 4, 5}` for a concrete real
  algebraic base `|β| > 1`. Both variants are formalized here with
  `IsStronglyEchoingUniform.isStronglyEchoing`; for the Fibonacci word, the stronger uniform
  condition holds (`isStronglyEchoingUniform_fibonacciFinWord`).
-/

@[expose] public section

namespace Papers.arxiv_2405_05279

/-! ### 1. Discrete Intervals, Ordering, Distance, Density, and Asymptotic Bounds -/

section NatIntervals

/-- A finite set of natural numbers is a discrete interval if it equals `Finset.Icc a b` for
some `a ≤ b`. -/
def IsNatInterval (I : Finset ℕ) : Prop :=
  ∃ a b : ℕ, a ≤ b ∧ I = Finset.Icc a b

/-- Definitional unfolding of `IsNatInterval`. -/
theorem isNatInterval_def (I : Finset ℕ) :
    IsNatInterval I = ∃ a b : ℕ, a ≤ b ∧ I = Finset.Icc a b :=
  rfl

/-- Characterization of `IsNatInterval`. -/
theorem isNatInterval_iff {I : Finset ℕ} :
    IsNatInterval I ↔ ∃ a b : ℕ, a ≤ b ∧ I = Finset.Icc a b :=
  Iff.rfl

/-- Every discrete interval in `ℕ` is nonempty. -/
theorem IsNatInterval.nonempty {I : Finset ℕ} (hI : IsNatInterval I) : I.Nonempty := by
  obtain ⟨a, b, hab, rfl⟩ := hI
  exact ⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab⟩⟩

/-- A finite set of natural numbers is a discrete interval iff it is nonempty and order-connected.
-/
theorem isNatInterval_iff_nonempty_and_ordConnected {I : Finset ℕ} :
    IsNatInterval I ↔ I.Nonempty ∧ Set.OrdConnected (I : Set ℕ) := by
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab⟩⟩, ?_⟩
    simpa only [Finset.coe_Icc] using Set.ordConnected_Icc
  · rintro ⟨hne, hord⟩
    refine ⟨I.min' hne, I.max' hne, I.min'_le _ (I.max'_mem hne), ?_⟩
    ext x
    simp only [Finset.mem_Icc]
    exact ⟨fun hx ↦ ⟨I.min'_le x hx, I.le_max' x hx⟩,
      fun hx ↦ Finset.mem_coe.1 <|
        hord.out (Finset.mem_coe.2 (I.min'_mem hne)) (Finset.mem_coe.2 (I.max'_mem hne)) hx⟩

/-- Every singleton `{a}` in `ℕ` is a discrete interval. -/
@[simp]
theorem isNatInterval_singleton (a : ℕ) : IsNatInterval {a} :=
  ⟨a, a, le_rfl, (Finset.Icc_self a).symm⟩

/-- Every nonempty closed interval `Finset.Icc a b` (`a ≤ b`) in `ℕ` is a discrete interval. -/
@[simp]
theorem isNatInterval_Icc {a b : ℕ} (h : a ≤ b) : IsNatInterval (Finset.Icc a b) :=
  ⟨a, b, h, rfl⟩

private lemma min'_eq_of_eq_Icc {S : Finset ℕ} {a b : ℕ}
    (hS : S = Finset.Icc a b) (hab : a ≤ b) (hne : S.Nonempty) :
    S.min' hne = a :=
  le_antisymm
    (Finset.min'_le _ _ (by rw [hS]; exact Finset.mem_Icc.2 ⟨le_rfl, hab⟩))
    (Finset.le_min' _ _ _ fun x hx ↦ by rw [hS, Finset.mem_Icc] at hx; exact hx.1)

private lemma max'_eq_of_eq_Icc {S : Finset ℕ} {a b : ℕ}
    (hS : S = Finset.Icc a b) (hab : a ≤ b) (hne : S.Nonempty) :
    S.max' hne = b :=
  le_antisymm
    (Finset.max'_le _ _ _ fun x hx ↦ by rw [hS, Finset.mem_Icc] at hx; exact hx.2)
    (Finset.le_max' _ _ (by rw [hS]; exact Finset.mem_Icc.2 ⟨hab, le_rfl⟩))

/-- A discrete interval equals `Finset.Icc (I.min' _) (I.max' _)`. -/
theorem IsNatInterval.eq_Icc_min'_max' {I : Finset ℕ} (hI : IsNatInterval I) :
    I = Finset.Icc (I.min' hI.nonempty) (I.max' hI.nonempty) := by
  obtain ⟨a, b, hab, rfl⟩ := hI
  have hne : (Finset.Icc a b).Nonempty := ⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab⟩⟩
  rw [min'_eq_of_eq_Icc rfl hab hne, max'_eq_of_eq_Icc rfl hab hne]

/-- The cardinality of a discrete interval `I` in `ℕ` equals `max(I) - min(I) + 1`. -/
theorem IsNatInterval.card_eq_max_sub_min_add_one {I : Finset ℕ} (hI : IsNatInterval I) :
    I.card = I.max' hI.nonempty - I.min' hI.nonempty + 1 := by
  have hle : I.min' hI.nonempty ≤ I.max' hI.nonempty :=
    I.min'_le _ (I.max'_mem hI.nonempty)
  conv_lhs => rw [hI.eq_Icc_min'_max']
  rw [Nat.card_Icc]
  omega

/-- The empty finset is not a discrete interval. -/
theorem not_isNatInterval_empty : ¬ IsNatInterval (∅ : Finset ℕ) :=
  fun h ↦ by simpa using h.nonempty

/-- The two-point set `{0, 2}` with a gap is not a discrete interval. -/
theorem not_isNatInterval_zero_two : ¬ IsNatInterval ({0, 2} : Finset ℕ) := by
  intro h
  have h0 : (0 : ℕ) ∈ (({0, 2} : Finset ℕ) : Set ℕ) := by simp
  have h2 : (2 : ℕ) ∈ (({0, 2} : Finset ℕ) : Set ℕ) := by simp
  have h1 : (1 : ℕ) ∈ ({0, 2} : Finset ℕ) :=
    Finset.mem_coe.1 <| (isNatInterval_iff_nonempty_and_ordConnected.1 h).2.out h0 h2
      ⟨Nat.zero_le 1, by omega⟩
  simp at h1

/-- Strict interval ordering on finite sets of natural numbers: `I < J` holds iff every element of
`I` is strictly less than every element of `J`. -/
def NatIntervalLt (I J : Finset ℕ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ J, a < b

/-- Definitional unfolding of `NatIntervalLt`. -/
theorem natIntervalLt_def (I J : Finset ℕ) :
    NatIntervalLt I J = ∀ a ∈ I, ∀ b ∈ J, a < b :=
  rfl

/-- Equivalence characterization of `NatIntervalLt`. -/
@[simp, grind =]
theorem natIntervalLt_iff {I J : Finset ℕ} :
    NatIntervalLt I J ↔ ∀ a ∈ I, ∀ b ∈ J, a < b :=
  Iff.rfl

/-- Strictly ordered finite sets of natural numbers are disjoint. -/
theorem NatIntervalLt.disjoint {I J : Finset ℕ} (h : NatIntervalLt I J) : Disjoint I J :=
  Finset.disjoint_left.2 fun x hxI hxJ ↦ (h x hxI x hxJ).false

/-- Transitivity of `NatIntervalLt` through a nonempty middle finset. -/
theorem NatIntervalLt.trans {I J K : Finset ℕ}
    (hIJ : NatIntervalLt I J) (hJK : NatIntervalLt J K) (hJ : J.Nonempty) :
    NatIntervalLt I K := by
  obtain ⟨b, hb⟩ := hJ
  exact fun a ha c hc ↦ (hIJ a ha b hb).trans (hJK b hb c hc)

/-- For nonempty finite sets of natural numbers, `NatIntervalLt I J` holds iff `max(I) < min(J)`.
-/
theorem natIntervalLt_iff_max_lt_min {I J : Finset ℕ} (hI : I.Nonempty) (hJ : J.Nonempty) :
    NatIntervalLt I J ↔ I.max' hI < J.min' hJ :=
  ⟨fun h ↦ h _ (I.max'_mem hI) _ (J.min'_mem hJ),
    fun h a ha b hb ↦ (I.le_max' a ha).trans_lt (h.trans_le (J.min'_le b hb))⟩

/-- Strict monotonicity of `NatIntervalLt` along an infinite chain of nonempty finsets. -/
theorem NatIntervalLt.of_chain_lt {I : ℕ → Finset ℕ}
    (hne : ∀ j : ℕ, (I j).Nonempty) (hlt : ∀ j : ℕ, NatIntervalLt (I j) (I (j + 1)))
    {j k : ℕ} (hjk : j < k) : NatIntervalLt (I j) (I k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hlt_k | rfl
    · exact (ih hlt_k).trans (hlt k) (hne k)
    · exact hlt j

/-- Every element of `I j` in a chain `I 0 < I 1 < ⋯` of nonempty finsets satisfies `j ≤ x`. -/
theorem le_of_mem_natIntervalLt_chain {I : ℕ → Finset ℕ}
    (hne : ∀ j : ℕ, (I j).Nonempty)
    (hlt : ∀ j : ℕ, NatIntervalLt (I j) (I (j + 1)))
    {j x : ℕ} (hx : x ∈ I j) : j ≤ x := by
  induction j generalizing x with
  | zero => exact Nat.zero_le x
  | succ j ih =>
    obtain ⟨y, hy⟩ := hne j
    have hyx : y < x := hlt j y hy x hx
    have hjy : j ≤ y := ih hy
    omega

/-- In a chain of nonempty finsets, `(Finset.Icc 1 δ).biUnion I` is nonempty whenever `1 ≤ δ`. -/
theorem biUnion_Icc_one_nonempty {I : ℕ → Finset ℕ}
    (hne : ∀ j : ℕ, (I j).Nonempty) {δ : ℕ} (hδ : 1 ≤ δ) :
    ((Finset.Icc 1 δ).biUnion I).Nonempty := by
  obtain ⟨x, hx⟩ := hne 1
  exact ⟨x, Finset.mem_biUnion.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hδ⟩, hx⟩⟩

/-- In a chain `I 0 < I 1 < ⋯` of nonempty finsets, `1 ≤ max((Finset.Icc 1 δ).biUnion I)` whenever
`1 ≤ δ`. -/
theorem one_le_max'_biUnion_Icc_one {I : ℕ → Finset ℕ}
    (hne : ∀ j : ℕ, (I j).Nonempty)
    (hlt : ∀ j : ℕ, NatIntervalLt (I j) (I (j + 1)))
    {δ : ℕ} (hδ : 1 ≤ δ) (hS : ((Finset.Icc 1 δ).biUnion I).Nonempty) :
    1 ≤ ((Finset.Icc 1 δ).biUnion I).max' hS := by
  obtain ⟨x, hx⟩ := hne 1
  have hx1 : 1 ≤ x := le_of_mem_natIntervalLt_chain hne hlt hx
  have hxS : x ∈ (Finset.Icc 1 δ).biUnion I :=
    Finset.mem_biUnion.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hδ⟩, hx⟩
  exact hx1.trans (Finset.le_max' _ x hxS)

/-- In a chain of nonempty finsets, the maximum of `(Finset.Icc 1 δ).biUnion I` equals
`(I δ).max' _` whenever `1 ≤ δ`. -/
theorem max'_biUnion_Icc_one_eq_max' {I : ℕ → Finset ℕ}
    (hne : ∀ j : ℕ, (I j).Nonempty) (hlt : ∀ j : ℕ, NatIntervalLt (I j) (I (j + 1)))
    {δ : ℕ} (hδ : 1 ≤ δ) (hS : ((Finset.Icc 1 δ).biUnion I).Nonempty) :
    ((Finset.Icc 1 δ).biUnion I).max' hS = (I δ).max' (hne δ) := by
  refine le_antisymm ?_ ?_
  · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 hx
    rw [Finset.mem_Icc] at hj
    rcases eq_or_lt_of_le hj.2 with rfl | hjδ
    · exact Finset.le_max' _ x hxj
    · exact ((NatIntervalLt.of_chain_lt hne hlt hjδ x hxj _ ((I δ).max'_mem (hne δ))).le)
  · exact Finset.max'_le _ _ _ fun x hx ↦
      Finset.le_max' _ x (Finset.mem_biUnion.2 ⟨δ, Finset.mem_Icc.2 ⟨hδ, le_rfl⟩, hx⟩)

/-- Minimum distance `min {|a - b| : a ∈ I, b ∈ J}` between two nonempty finite sets of natural
numbers. -/
def natSetDist (I J : Finset ℕ) (hI : I.Nonempty) (hJ : J.Nonempty) : ℕ :=
  ((I ×ˢ J).image fun p ↦ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))).min'
    ⟨Int.natAbs ((hI.choose : ℤ) - (hJ.choose : ℤ)),
      Finset.mem_image.2 ⟨(hI.choose, hJ.choose),
        Finset.mem_product.2 ⟨hI.choose_spec, hJ.choose_spec⟩, rfl⟩⟩

/-- Definitional unfolding of `natSetDist`. -/
theorem natSetDist_def (I J : Finset ℕ) (hI : I.Nonempty) (hJ : J.Nonempty) :
    natSetDist I J hI hJ =
      ((I ×ˢ J).image fun p ↦ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))).min'
        ⟨Int.natAbs ((hI.choose : ℤ) - (hJ.choose : ℤ)),
          Finset.mem_image.2 ⟨(hI.choose, hJ.choose),
            Finset.mem_product.2 ⟨hI.choose_spec, hJ.choose_spec⟩, rfl⟩⟩ :=
  rfl

/-- Symmetry of the set distance `natSetDist`. -/
theorem natSetDist_comm (I J : Finset ℕ) (hI : I.Nonempty) (hJ : J.Nonempty) :
    natSetDist I J hI hJ = natSetDist J I hJ hI := by
  have himg : ((I ×ˢ J).image fun p ↦ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))) =
      ((J ×ˢ I).image fun p ↦ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))) := by
    ext d
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      exact ⟨b, a, ⟨hb, ha⟩, by omega⟩
    · rintro ⟨b, a, ⟨hb, ha⟩, rfl⟩
      exact ⟨a, b, ⟨ha, hb⟩, by omega⟩
  simp only [natSetDist, himg]

/-- When `NatIntervalLt I J`, the distance between `I` and `J` equals `min(J) - max(I)`. -/
theorem natSetDist_eq_min_sub_max {I J : Finset ℕ} {hI : I.Nonempty} {hJ : J.Nonempty}
    (hlt : NatIntervalLt I J) :
    natSetDist I J hI hJ = J.min' hJ - I.max' hI := by
  have hmax_lt : I.max' hI < J.min' hJ := (natIntervalLt_iff_max_lt_min hI hJ).1 hlt
  refine le_antisymm ?_ ?_
  · have hmem : J.min' hJ - I.max' hI ∈
        (I ×ˢ J).image fun p ↦ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) := by
      refine Finset.mem_image.2 ⟨(I.max' hI, J.min' hJ),
        Finset.mem_product.2 ⟨I.max'_mem hI, J.min'_mem hJ⟩, ?_⟩
      omega
    exact Finset.min'_le _ _ hmem
  · refine Finset.le_min' _ _ _ fun d hd ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
    rw [Finset.mem_product] at hp
    have hp1 : p.1 ≤ I.max' hI := I.le_max' p.1 hp.1
    have hp2 : J.min' hJ ≤ p.2 := J.min'_le p.2 hp.2
    omega

/-- When `NatIntervalLt I J`, `1 ≤ natSetDist I J hI hJ`. -/
theorem one_le_natSetDist {I J : Finset ℕ} {hI : I.Nonempty} {hJ : J.Nonempty}
    (hlt : NatIntervalLt I J) : 1 ≤ natSetDist I J hI hJ := by
  rw [natSetDist_eq_min_sub_max hlt]
  have hmax_lt : I.max' hI < J.min' hJ := (natIntervalLt_iff_max_lt_min hI hJ).1 hlt
  omega

/-- Density `|S| / max(S)` of a nonempty finite set of natural numbers (totalized to `0` if
`S = {0}`). -/
noncomputable def finsetDensity (S : Finset ℕ) (hS : S.Nonempty) : ℝ :=
  (S.card : ℝ) / (S.max' hS : ℝ)

/-- Definitional unfolding of `finsetDensity`. -/
theorem finsetDensity_def (S : Finset ℕ) (hS : S.Nonempty) :
    finsetDensity S hS = (S.card : ℝ) / (S.max' hS : ℝ) :=
  rfl

/-- `finsetDensity` is always nonnegative. -/
theorem finsetDensity_nonneg (S : Finset ℕ) (hS : S.Nonempty) : 0 ≤ finsetDensity S hS := by
  unfold finsetDensity
  positivity

/-- A nonempty finite set of positive integers has density at most `1`. -/
theorem finsetDensity_le_one_of_pos {S : Finset ℕ} (hS : S.Nonempty) (hpos : ∀ x ∈ S, 1 ≤ x) :
    finsetDensity S hS ≤ 1 := by
  unfold finsetDensity
  have hcard : S.card ≤ S.max' hS := by
    simpa [Nat.card_Icc] using Finset.card_le_card (α := ℕ)
      (fun x hx ↦ Finset.mem_Icc.2 ⟨hpos x hx, S.le_max' x hx⟩)
  obtain ⟨x₀, hx₀⟩ := hS
  have hmax_pos : (0 : ℝ) < (S.max' ⟨x₀, hx₀⟩ : ℝ) := by
    exact_mod_cast (hpos x₀ hx₀).trans (S.le_max' x₀ hx₀)
  exact (div_le_one hmax_pos).2 (by exact_mod_cast hcard)

/-- Interval-counting upper bound: along a chain `{0} = I 0 < I 1 < ⋯` of discrete intervals
covering `δ ≥ 1` steps with consecutive distances at most `C` and union density at most `1 / 2`,
the maximum element of `(Finset.Icc 1 δ).biUnion I` is at most `2 * δ * C`. -/
theorem max'_biUnion_Icc_le_of_finsetDensity_le_half {I : ℕ → Finset ℕ}
    (h0 : I 0 = {0}) (hInt : ∀ j : ℕ, IsNatInterval (I j))
    (hLt : ∀ j : ℕ, NatIntervalLt (I j) (I (j + 1)))
    {δ : ℕ} (hδ : 1 ≤ δ) (hne : ((Finset.Icc 1 δ).biUnion I).Nonempty)
    (hden : finsetDensity ((Finset.Icc 1 δ).biUnion I) hne ≤ 1 / 2)
    {C : ℝ} (hC : ∀ j < δ,
      (natSetDist (I j) (I (j + 1)) (hInt j).nonempty (hInt (j + 1)).nonempty : ℝ) ≤ C) :
    (((Finset.Icc 1 δ).biUnion I).max' hne : ℝ) ≤ 2 * (δ : ℝ) * C := by
  set S : Finset ℕ := (Finset.Icc 1 δ).biUnion I
  set M : ℕ := S.max' hne
  have hneI : ∀ j : ℕ, (I j).Nonempty := fun j ↦ (hInt j).nonempty
  have hM_eq : M = (I δ).max' (hneI δ) := max'_biUnion_Icc_one_eq_max' hneI hLt hδ hne
  have hM_pos : 1 ≤ M := one_le_max'_biUnion_Icc_one hneI hLt hδ hne
  set G : Finset ℕ := (Finset.range δ).biUnion fun j ↦
    Finset.Ioo ((I j).max' (hneI j)) ((I (j + 1)).min' (hneI (j + 1)))
  have hcover : Finset.Icc 0 M ⊆ ({0} ∪ S) ∪ G := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    let J : Finset ℕ := (Finset.range (δ + 1)).filter fun j ↦ (I j).min' (hneI j) ≤ x
    have h0J : 0 ∈ J := Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.zero_lt_succ δ), by simp [h0]⟩
    let j : ℕ := J.max' ⟨0, h0J⟩
    have hjJ := Finset.mem_filter.1 (J.max'_mem ⟨0, h0J⟩)
    have hjδ : j ≤ δ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hjJ.1)
    by_cases hxmax : x ≤ (I j).max' (hneI j)
    · have hxIj : x ∈ I j := by
        rw [(hInt j).eq_Icc_min'_max']; exact Finset.mem_Icc.2 ⟨hjJ.2, hxmax⟩
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by rwa [hj0, h0] at hxIj))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨j, Finset.mem_Icc.2 ⟨hjpos, hjδ⟩, hxIj⟩))
    · push Not at hxmax
      have hj_lt : j < δ := by
        rcases eq_or_lt_of_le hjδ with hj_eq | hlt
        · have : x ≤ (I δ).max' (hneI δ) := hM_eq ▸ hx.2
          rw [hj_eq] at hxmax; omega
        · exact hlt
      have hx_lt_min : x < (I (j + 1)).min' (hneI (j + 1)) := by
        by_contra! hle
        have hmem : j + 1 ∈ J := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hle⟩
        have := J.le_max' (j + 1) hmem
        change j + 1 ≤ j at this; omega
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨j, Finset.mem_range.2 hj_lt, Finset.mem_Ioo.2 ⟨hxmax, hx_lt_min⟩⟩)
  have hcard_le : M + 1 ≤ 1 + S.card + G.card := by
    have h1 : (Finset.Icc 0 M).card ≤ (({0} ∪ S) ∪ G).card := Finset.card_le_card hcover
    have h2 : (({0} ∪ S) ∪ G).card ≤ ({0} ∪ S).card + G.card := Finset.card_union_le _ _
    have h3 : ({0} ∪ S).card ≤ ({0} : Finset ℕ).card + S.card := Finset.card_union_le _ _
    simp only [Nat.card_Icc, Finset.card_singleton] at h1 h3; omega
  have hG_le : (G.card : ℝ) ≤ (δ : ℝ) * C := by
    have hbi : (G.card : ℝ) ≤ ∑ j ∈ Finset.range δ,
        ((Finset.Ioo ((I j).max' (hneI j)) ((I (j + 1)).min' (hneI (j + 1)))).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine hbi.trans ((Finset.sum_le_sum fun j hj ↦ (?_ : _ ≤ C)).trans_eq
      (by simp [nsmul_eq_mul]))
    rw [Nat.card_Ioo, ← natSetDist_eq_min_sub_max (hLt j)]
    exact (by exact_mod_cast Nat.sub_le _ 1 :
      ((natSetDist (I j) (I (j + 1)) (hneI j) (hneI (j + 1)) - 1 : ℕ) : ℝ) ≤ _).trans
      (hC j (Finset.mem_range.1 hj))
  have hS_le : (S.card : ℝ) ≤ (1 / 2 : ℝ) * (M : ℝ) := by
    rw [finsetDensity_def] at hden
    exact (div_le_iff₀ (by exact_mod_cast hM_pos : (0 : ℝ) < (M : ℝ))).1 hden
  have hM_cast : (M : ℝ) + 1 ≤ 1 + (S.card : ℝ) + (G.card : ℝ) := by exact_mod_cast hcard_le
  linarith

end NatIntervals

/-! ### 2. Echoing and Strongly Echoing Infinite Words -/

section EchoingDefs

/-- An infinite word `u : ℕ → α` is echoing if for every `ε > 0` there exist shift pairs
`r n < s n` and chains of discrete intervals `{0} = I n 0 < I n 1 < ⋯` covering the mismatches
between `u (· + s n)` and `u (· + r n)` with asymptotic density at most `ε`, strictly increasing
`s`, and expanding gaps `s n - r n ≫ s n` and `d(I n j, I n (j + 1)) ≫ s n` uniformly in `j`. -/
def IsEchoing {α : Type*} (u : ℕ → α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (r s : ℕ → ℕ) (I : ℕ → ℕ → Finset ℕ),
    (∀ n : ℕ, r n < s n) ∧ (∀ n : ℕ, I n 0 = {0}) ∧ (∀ n j : ℕ, IsNatInterval (I n j)) ∧
    (∀ n j : ℕ, NatIntervalLt (I n j) (I n (j + 1))) ∧
    (∀ n i : ℕ, u (i + s n) ≠ u (i + r n) → ∃ j : ℕ, 1 ≤ j ∧ i ∈ I n j) ∧
    (∃ δ₀ : ℕ, 1 ≤ δ₀ ∧ ∃ n₀ : ℕ, ∀ δ ≥ δ₀, ∀ n ≥ n₀,
      ∀ hne : ((Finset.Icc 1 δ).biUnion (I n)).Nonempty,
        finsetDensity ((Finset.Icc 1 δ).biUnion (I n)) hne ≤ ε) ∧
    StrictMono s ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, c₁ * (s n : ℝ) ≤ ((s n - r n : ℕ) : ℝ)) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ j : ℕ, ∀ h₁ h₂,
      c₂ * (s n : ℝ) ≤ (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ))

/-- Definitional unfolding of `IsEchoing`. -/
theorem isEchoing_def {α : Type*} (u : ℕ → α) :
    IsEchoing u = (∀ ε : ℝ, 0 < ε → ∃ (r s : ℕ → ℕ) (I : ℕ → ℕ → Finset ℕ),
      (∀ n : ℕ, r n < s n) ∧ (∀ n : ℕ, I n 0 = {0}) ∧ (∀ n j : ℕ, IsNatInterval (I n j)) ∧
      (∀ n j : ℕ, NatIntervalLt (I n j) (I n (j + 1))) ∧
      (∀ n i : ℕ, u (i + s n) ≠ u (i + r n) → ∃ j : ℕ, 1 ≤ j ∧ i ∈ I n j) ∧
      (∃ δ₀ : ℕ, 1 ≤ δ₀ ∧ ∃ n₀ : ℕ, ∀ δ ≥ δ₀, ∀ n ≥ n₀,
        ∀ hne : ((Finset.Icc 1 δ).biUnion (I n)).Nonempty,
          finsetDensity ((Finset.Icc 1 δ).biUnion (I n)) hne ≤ ε) ∧
      StrictMono s ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, c₁ * (s n : ℝ) ≤ ((s n - r n : ℕ) : ℝ)) ∧
      (∃ c₂ : ℝ, 0 < c₂ ∧ ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ j : ℕ, ∀ h₁ h₂,
        c₂ * (s n : ℝ) ≤ (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ))) := rfl

/-- Equivalence characterization of `IsEchoing`. -/
@[simp, grind =]
theorem isEchoing_iff {α : Type*} {u : ℕ → α} :
    IsEchoing u ↔ ∀ ε : ℝ, 0 < ε → ∃ (r s : ℕ → ℕ) (I : ℕ → ℕ → Finset ℕ),
      (∀ n : ℕ, r n < s n) ∧ (∀ n : ℕ, I n 0 = {0}) ∧ (∀ n j : ℕ, IsNatInterval (I n j)) ∧
      (∀ n j : ℕ, NatIntervalLt (I n j) (I n (j + 1))) ∧
      (∀ n i : ℕ, u (i + s n) ≠ u (i + r n) → ∃ j : ℕ, 1 ≤ j ∧ i ∈ I n j) ∧
      (∃ δ₀ : ℕ, 1 ≤ δ₀ ∧ ∃ n₀ : ℕ, ∀ δ ≥ δ₀, ∀ n ≥ n₀,
        ∀ hne : ((Finset.Icc 1 δ).biUnion (I n)).Nonempty,
          finsetDensity ((Finset.Icc 1 δ).biUnion (I n)) hne ≤ ε) ∧
      StrictMono s ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, c₁ * (s n : ℝ) ≤ ((s n - r n : ℕ) : ℝ)) ∧
      (∃ c₂ : ℝ, 0 < c₂ ∧ ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ j : ℕ, ∀ h₁ h₂,
        c₂ * (s n : ℝ) ≤ (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ)) := Iff.rfl

/-- Post-composition by any map preserves `IsEchoing`. -/
theorem IsEchoing.comp {α β : Type*} {u : ℕ → α} (hu : IsEchoing u) (f : α → β) :
    IsEchoing (f ∘ u) := by
  intro ε hε
  obtain ⟨r, s, I, hrs, h0, hInt, hLt, hcov, hden, hs, hc1, hc2⟩ := hu ε hε
  exact ⟨r, s, I, hrs, h0, hInt, hLt,
    fun n i hi ↦ hcov n i fun heq ↦ hi (congrArg f heq), hden, hs, hc1, hc2⟩

/-- Post-composition by an injective map preserves and reflects `IsEchoing`. -/
theorem isEchoing_comp_iff {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {u : ℕ → α} :
    IsEchoing (f ∘ u) ↔ IsEchoing u := by
  refine ⟨fun hcomp ε hε ↦ ?_, fun hu ↦ hu.comp f⟩
  obtain ⟨r, s, I, hrs, h0, hInt, hLt, hcov, hden, hs, hc1, hc2⟩ := hcomp ε hε
  exact ⟨r, s, I, hrs, h0, hInt, hLt,
    fun n i hi ↦ hcov n i fun heq ↦ hi (hf heq), hden, hs, hc1, hc2⟩

/-- An infinite word `u : ℕ → Fin b` is strongly echoing (infinitely-often non-vanishing
formulation matching the proof requirements of the paper) if it satisfies the echoing conditions
together with a uniform upper bound `d(I n j, I n (j + 1)) ≤ c₃ * s n` and the existence, for
every algebraic `β : ℂ` with `1 < ‖β‖`, of indices `1 ≤ j₀ < j₁` at which the weighted difference
polynomials evaluated at `β⁻¹` are both nonzero for infinitely many `n`. -/
def IsStronglyEchoing {b : ℕ} (u : ℕ → Fin b) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (r s : ℕ → ℕ) (I : ℕ → ℕ → Finset ℕ),
    (∀ n : ℕ, r n < s n) ∧ (∀ n : ℕ, I n 0 = {0}) ∧ (∀ n j : ℕ, IsNatInterval (I n j)) ∧
    (∀ n j : ℕ, NatIntervalLt (I n j) (I n (j + 1))) ∧
    (∀ n i : ℕ, u (i + s n) ≠ u (i + r n) → ∃ j : ℕ, 1 ≤ j ∧ i ∈ I n j) ∧
    (∃ δ₀ : ℕ, 1 ≤ δ₀ ∧ ∃ n₀ : ℕ, ∀ δ ≥ δ₀, ∀ n ≥ n₀,
      ∀ hne : ((Finset.Icc 1 δ).biUnion (I n)).Nonempty,
        finsetDensity ((Finset.Icc 1 δ).biUnion (I n)) hne ≤ ε) ∧
    StrictMono s ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, c₁ * (s n : ℝ) ≤ ((s n - r n : ℕ) : ℝ)) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ j : ℕ, ∀ h₁ h₂,
      c₂ * (s n : ℝ) ≤ (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ)) ∧
    (∃ c₃ : ℝ, 0 < c₃ ∧ ∃ n₃ : ℕ, ∀ n ≥ n₃, ∀ j : ℕ, ∀ h₁ h₂,
      (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ) ≤ c₃ * (s n : ℝ)) ∧
    (∀ β : ℂ, IsAlgebraic ℚ β → 1 < ‖β‖ → ∃ j₀ j₁ : ℕ, 1 ≤ j₀ ∧ j₀ < j₁ ∧
      ∃ᶠ n in Filter.atTop,
        (∑ i ∈ I n j₀, (((u (i + s n) : ℕ) : ℂ) - ((u (i + r n) : ℕ) : ℂ)) * (β ^ i)⁻¹ ≠ 0) ∧
        (∑ i ∈ I n j₁, (((u (i + s n) : ℕ) : ℂ) - ((u (i + r n) : ℕ) : ℂ)) * (β ^ i)⁻¹ ≠ 0))

/-- Definitional unfolding of `IsStronglyEchoing`. -/
theorem isStronglyEchoing_def {b : ℕ} (u : ℕ → Fin b) :
    IsStronglyEchoing u = (∀ ε : ℝ, 0 < ε → ∃ (r s : ℕ → ℕ) (I : ℕ → ℕ → Finset ℕ),
      (∀ n : ℕ, r n < s n) ∧ (∀ n : ℕ, I n 0 = {0}) ∧ (∀ n j : ℕ, IsNatInterval (I n j)) ∧
      (∀ n j : ℕ, NatIntervalLt (I n j) (I n (j + 1))) ∧
      (∀ n i : ℕ, u (i + s n) ≠ u (i + r n) → ∃ j : ℕ, 1 ≤ j ∧ i ∈ I n j) ∧
      (∃ δ₀ : ℕ, 1 ≤ δ₀ ∧ ∃ n₀ : ℕ, ∀ δ ≥ δ₀, ∀ n ≥ n₀,
        ∀ hne : ((Finset.Icc 1 δ).biUnion (I n)).Nonempty,
          finsetDensity ((Finset.Icc 1 δ).biUnion (I n)) hne ≤ ε) ∧
      StrictMono s ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, c₁ * (s n : ℝ) ≤ ((s n - r n : ℕ) : ℝ)) ∧
      (∃ c₂ : ℝ, 0 < c₂ ∧ ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ j : ℕ, ∀ h₁ h₂,
        c₂ * (s n : ℝ) ≤ (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ)) ∧
      (∃ c₃ : ℝ, 0 < c₃ ∧ ∃ n₃ : ℕ, ∀ n ≥ n₃, ∀ j : ℕ, ∀ h₁ h₂,
        (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ) ≤ c₃ * (s n : ℝ)) ∧
      (∀ β : ℂ, IsAlgebraic ℚ β → 1 < ‖β‖ → ∃ j₀ j₁ : ℕ, 1 ≤ j₀ ∧ j₀ < j₁ ∧
        ∃ᶠ n in Filter.atTop,
          (∑ i ∈ I n j₀, (((u (i + s n) : ℕ) : ℂ) - ((u (i + r n) : ℕ) : ℂ)) * (β ^ i)⁻¹ ≠ 0) ∧
          (∑ i ∈ I n j₁, (((u (i + s n) : ℕ) : ℂ) - ((u (i + r n) : ℕ) : ℂ)) * (β ^ i)⁻¹ ≠ 0))) :=
  rfl

/-- Equivalence characterization of `IsStronglyEchoing`. -/
@[simp, grind =]
theorem isStronglyEchoing_iff {b : ℕ} {u : ℕ → Fin b} :
    IsStronglyEchoing u ↔ ∀ ε : ℝ, 0 < ε → ∃ (r s : ℕ → ℕ) (I : ℕ → ℕ → Finset ℕ),
      (∀ n : ℕ, r n < s n) ∧ (∀ n : ℕ, I n 0 = {0}) ∧ (∀ n j : ℕ, IsNatInterval (I n j)) ∧
      (∀ n j : ℕ, NatIntervalLt (I n j) (I n (j + 1))) ∧
      (∀ n i : ℕ, u (i + s n) ≠ u (i + r n) → ∃ j : ℕ, 1 ≤ j ∧ i ∈ I n j) ∧
      (∃ δ₀ : ℕ, 1 ≤ δ₀ ∧ ∃ n₀ : ℕ, ∀ δ ≥ δ₀, ∀ n ≥ n₀,
        ∀ hne : ((Finset.Icc 1 δ).biUnion (I n)).Nonempty,
          finsetDensity ((Finset.Icc 1 δ).biUnion (I n)) hne ≤ ε) ∧
      StrictMono s ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, c₁ * (s n : ℝ) ≤ ((s n - r n : ℕ) : ℝ)) ∧
      (∃ c₂ : ℝ, 0 < c₂ ∧ ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ j : ℕ, ∀ h₁ h₂,
        c₂ * (s n : ℝ) ≤ (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ)) ∧
      (∃ c₃ : ℝ, 0 < c₃ ∧ ∃ n₃ : ℕ, ∀ n ≥ n₃, ∀ j : ℕ, ∀ h₁ h₂,
        (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ) ≤ c₃ * (s n : ℝ)) ∧
      (∀ β : ℂ, IsAlgebraic ℚ β → 1 < ‖β‖ → ∃ j₀ j₁ : ℕ, 1 ≤ j₀ ∧ j₀ < j₁ ∧
        ∃ᶠ n in Filter.atTop,
          (∑ i ∈ I n j₀, (((u (i + s n) : ℕ) : ℂ) - ((u (i + r n) : ℕ) : ℂ)) * (β ^ i)⁻¹ ≠ 0) ∧
          (∑ i ∈ I n j₁, (((u (i + s n) : ℕ) : ℂ) - ((u (i + r n) : ℕ) : ℂ)) * (β ^ i)⁻¹ ≠ 0)) :=
  Iff.rfl

/-- Literal uniform version of strong echoing where the non-vanishing property holds for all
`n : ℕ`. -/
def IsStronglyEchoingUniform {b : ℕ} (u : ℕ → Fin b) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (r s : ℕ → ℕ) (I : ℕ → ℕ → Finset ℕ),
    (∀ n : ℕ, r n < s n) ∧ (∀ n : ℕ, I n 0 = {0}) ∧ (∀ n j : ℕ, IsNatInterval (I n j)) ∧
    (∀ n j : ℕ, NatIntervalLt (I n j) (I n (j + 1))) ∧
    (∀ n i : ℕ, u (i + s n) ≠ u (i + r n) → ∃ j : ℕ, 1 ≤ j ∧ i ∈ I n j) ∧
    (∃ δ₀ : ℕ, 1 ≤ δ₀ ∧ ∃ n₀ : ℕ, ∀ δ ≥ δ₀, ∀ n ≥ n₀,
      ∀ hne : ((Finset.Icc 1 δ).biUnion (I n)).Nonempty,
        finsetDensity ((Finset.Icc 1 δ).biUnion (I n)) hne ≤ ε) ∧
    StrictMono s ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, c₁ * (s n : ℝ) ≤ ((s n - r n : ℕ) : ℝ)) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ j : ℕ, ∀ h₁ h₂,
      c₂ * (s n : ℝ) ≤ (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ)) ∧
    (∃ c₃ : ℝ, 0 < c₃ ∧ ∃ n₃ : ℕ, ∀ n ≥ n₃, ∀ j : ℕ, ∀ h₁ h₂,
      (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ) ≤ c₃ * (s n : ℝ)) ∧
    (∀ β : ℂ, IsAlgebraic ℚ β → 1 < ‖β‖ → ∃ j₀ j₁ : ℕ, 1 ≤ j₀ ∧ j₀ < j₁ ∧ ∀ n : ℕ,
      (∑ i ∈ I n j₀, (((u (i + s n) : ℕ) : ℂ) - ((u (i + r n) : ℕ) : ℂ)) * (β ^ i)⁻¹ ≠ 0) ∧
      (∑ i ∈ I n j₁, (((u (i + s n) : ℕ) : ℂ) - ((u (i + r n) : ℕ) : ℂ)) * (β ^ i)⁻¹ ≠ 0))

/-- Definitional unfolding of `IsStronglyEchoingUniform`. -/
theorem isStronglyEchoingUniform_def {b : ℕ} (u : ℕ → Fin b) :
    IsStronglyEchoingUniform u = (∀ ε : ℝ, 0 < ε → ∃ (r s : ℕ → ℕ) (I : ℕ → ℕ → Finset ℕ),
      (∀ n : ℕ, r n < s n) ∧ (∀ n : ℕ, I n 0 = {0}) ∧ (∀ n j : ℕ, IsNatInterval (I n j)) ∧
      (∀ n j : ℕ, NatIntervalLt (I n j) (I n (j + 1))) ∧
      (∀ n i : ℕ, u (i + s n) ≠ u (i + r n) → ∃ j : ℕ, 1 ≤ j ∧ i ∈ I n j) ∧
      (∃ δ₀ : ℕ, 1 ≤ δ₀ ∧ ∃ n₀ : ℕ, ∀ δ ≥ δ₀, ∀ n ≥ n₀,
        ∀ hne : ((Finset.Icc 1 δ).biUnion (I n)).Nonempty,
          finsetDensity ((Finset.Icc 1 δ).biUnion (I n)) hne ≤ ε) ∧
      StrictMono s ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, c₁ * (s n : ℝ) ≤ ((s n - r n : ℕ) : ℝ)) ∧
      (∃ c₂ : ℝ, 0 < c₂ ∧ ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ j : ℕ, ∀ h₁ h₂,
        c₂ * (s n : ℝ) ≤ (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ)) ∧
      (∃ c₃ : ℝ, 0 < c₃ ∧ ∃ n₃ : ℕ, ∀ n ≥ n₃, ∀ j : ℕ, ∀ h₁ h₂,
        (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ) ≤ c₃ * (s n : ℝ)) ∧
      (∀ β : ℂ, IsAlgebraic ℚ β → 1 < ‖β‖ → ∃ j₀ j₁ : ℕ, 1 ≤ j₀ ∧ j₀ < j₁ ∧ ∀ n : ℕ,
        (∑ i ∈ I n j₀, (((u (i + s n) : ℕ) : ℂ) - ((u (i + r n) : ℕ) : ℂ)) * (β ^ i)⁻¹ ≠ 0) ∧
        (∑ i ∈ I n j₁, (((u (i + s n) : ℕ) : ℂ) - ((u (i + r n) : ℕ) : ℂ)) * (β ^ i)⁻¹ ≠ 0))) :=
  rfl

/-- Equivalence characterization of `IsStronglyEchoingUniform`. -/
@[simp, grind =]
theorem isStronglyEchoingUniform_iff {b : ℕ} {u : ℕ → Fin b} :
    IsStronglyEchoingUniform u ↔ ∀ ε : ℝ, 0 < ε → ∃ (r s : ℕ → ℕ) (I : ℕ → ℕ → Finset ℕ),
      (∀ n : ℕ, r n < s n) ∧ (∀ n : ℕ, I n 0 = {0}) ∧ (∀ n j : ℕ, IsNatInterval (I n j)) ∧
      (∀ n j : ℕ, NatIntervalLt (I n j) (I n (j + 1))) ∧
      (∀ n i : ℕ, u (i + s n) ≠ u (i + r n) → ∃ j : ℕ, 1 ≤ j ∧ i ∈ I n j) ∧
      (∃ δ₀ : ℕ, 1 ≤ δ₀ ∧ ∃ n₀ : ℕ, ∀ δ ≥ δ₀, ∀ n ≥ n₀,
        ∀ hne : ((Finset.Icc 1 δ).biUnion (I n)).Nonempty,
          finsetDensity ((Finset.Icc 1 δ).biUnion (I n)) hne ≤ ε) ∧
      StrictMono s ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, c₁ * (s n : ℝ) ≤ ((s n - r n : ℕ) : ℝ)) ∧
      (∃ c₂ : ℝ, 0 < c₂ ∧ ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ j : ℕ, ∀ h₁ h₂,
        c₂ * (s n : ℝ) ≤ (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ)) ∧
      (∃ c₃ : ℝ, 0 < c₃ ∧ ∃ n₃ : ℕ, ∀ n ≥ n₃, ∀ j : ℕ, ∀ h₁ h₂,
        (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ) ≤ c₃ * (s n : ℝ)) ∧
      (∀ β : ℂ, IsAlgebraic ℚ β → 1 < ‖β‖ → ∃ j₀ j₁ : ℕ, 1 ≤ j₀ ∧ j₀ < j₁ ∧ ∀ n : ℕ,
        (∑ i ∈ I n j₀, (((u (i + s n) : ℕ) : ℂ) - ((u (i + r n) : ℕ) : ℂ)) * (β ^ i)⁻¹ ≠ 0) ∧
        (∑ i ∈ I n j₁, (((u (i + s n) : ℕ) : ℂ) - ((u (i + r n) : ℕ) : ℂ)) * (β ^ i)⁻¹ ≠ 0)) :=
  Iff.rfl

/-- Uniformly strongly echoing words are strongly echoing. -/
theorem IsStronglyEchoingUniform.isStronglyEchoing {b : ℕ} {u : ℕ → Fin b}
    (hu : IsStronglyEchoingUniform u) : IsStronglyEchoing u := by
  intro ε hε
  obtain ⟨r, s, I, hrs, h0, hInt, hLt, hcov, hden, hs, hc1, hc2, hc3, hnv⟩ := hu ε hε
  refine ⟨r, s, I, hrs, h0, hInt, hLt, hcov, hden, hs, hc1, hc2, hc3, fun β hβ1 hβ2 ↦ ?_⟩
  obtain ⟨j₀, j₁, hj₀, hj₀₁, hfor⟩ := hnv β hβ1 hβ2
  exact ⟨j₀, j₁, hj₀, hj₀₁, (Filter.Eventually.of_forall hfor).frequently⟩

/-- Every strongly echoing word is echoing. -/
theorem IsStronglyEchoing.isEchoing {b : ℕ} {u : ℕ → Fin b}
    (hu : IsStronglyEchoing u) : IsEchoing u := by
  intro ε hε
  obtain ⟨r, s, I, hrs, h0, hInt, hLt, hcov, hden, hs, hc1, hc2, _, _⟩ := hu ε hε
  exact ⟨r, s, I, hrs, h0, hInt, hLt, hcov, hden, hs, hc1, hc2⟩

end EchoingDefs

/-! ### 3. Eventual Periodicity and Non-Degeneracy Witnesses -/

section EventuallyPeriodicAndWitnesses

private lemma periodic_add_mul {α : Type*} {u : ℕ → α} {p N : ℕ}
    (hN : ∀ i ≥ N, u (i + p) = u i) (k : ℕ) :
    ∀ i ≥ N, u (i + k * p) = u i := by
  induction k with
  | zero => intro i _; simp
  | succ k ih =>
    intro i hi
    rw [Nat.succ_mul, ← Nat.add_assoc, hN (i + k * p) (by omega), ih i hi]

/-- Every eventually periodic infinite word is echoing. -/
theorem isEchoing_of_isEventuallyPeriodicOneSided {α : Type*} {u : ℕ → α}
    (hu : InfiniteWord.IsEventuallyPeriodicOneSided u) : IsEchoing u := by
  obtain ⟨p, hp, N, hN⟩ := InfiniteWord.isEventuallyPeriodicOneSided_iff.1 hu
  intro ε hε
  let K : ℕ := Nat.ceil (1 / ε) + 2
  have hK2 : 2 ≤ K := by omega
  have hK_inv : 1 / (K : ℝ) < ε := by
    have hK_gt : 1 / ε < (K : ℝ) :=
      (Nat.le_ceil (1 / ε)).trans_lt (by exact_mod_cast (by omega : Nat.ceil (1 / ε) < K))
    rw [div_lt_iff₀ hε] at hK_gt
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (K : ℝ))).2 (by linarith)
  let r : ℕ → ℕ := fun _ ↦ N
  let s : ℕ → ℕ := fun n ↦ N + (n + 1) * p
  let I : ℕ → ℕ → Finset ℕ := fun n j ↦ if j = 0 then {0} else {j * K * s n}
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦
    Nat.lt_of_le_of_lt (Nat.zero_le N) (by dsimp only [s]; nlinarith [hp])
  have hI_pos : ∀ (n : ℕ) {j : ℕ}, j ≠ 0 → I n j = {j * K * s n} := by
    intro n j hj; simp [I, hj]
  have hLt : ∀ n j : ℕ, NatIntervalLt (I n j) (I n (j + 1)) := by
    intro n j a ha b hb
    have hs0 : 0 < s n := hs_pos n
    cases j with
    | zero =>
      simp only [I, ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Finset.mem_singleton] at ha hb
      subst ha hb; nlinarith
    | succ k =>
      rw [hI_pos n (Nat.succ_ne_zero k), Finset.mem_singleton] at ha
      rw [hI_pos n (Nat.succ_ne_zero (k + 1)), Finset.mem_singleton] at hb
      have hKs : 0 < K * s n := Nat.mul_pos (by omega) hs0
      subst ha hb; nlinarith
  refine ⟨r, s, I, ?_, ?_, ?_, hLt, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; have : 0 < (n + 1) * p := Nat.mul_pos (Nat.succ_pos n) hp; dsimp only [r, s]; omega
  · intro n; simp [I]
  · intro n j; dsimp only [I]; split_ifs <;> exact isNatInterval_singleton _
  · intro n i hne; exfalso; apply hne
    have hshift : i + s n = (i + r n) + (n + 1) * p := by dsimp only [r, s]; omega
    rw [hshift]; exact periodic_add_mul hN (n + 1) (i + r n) (by dsimp only [r]; omega)
  · refine ⟨1, le_rfl, 0, fun δ hδ n _ hne ↦ ?_⟩
    have hsub : (Finset.Icc 1 δ).biUnion (I n) ⊆ (Finset.Icc 1 δ).image fun j ↦ j * K * s n := by
      intro x hx
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 hx
      rw [Finset.mem_Icc] at hj; rw [hI_pos n (by omega), Finset.mem_singleton] at hxj
      exact Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 hj, hxj.symm⟩
    have hcard : ((Finset.Icc 1 δ).biUnion (I n)).card ≤ δ := by
      simpa using (Finset.card_le_card hsub).trans Finset.card_image_le
    have hmem_top : δ * K * s n ∈ (Finset.Icc 1 δ).biUnion (I n) :=
      Finset.mem_biUnion.2 ⟨δ, Finset.mem_Icc.2 ⟨hδ, le_rfl⟩,
        by rw [hI_pos n (by omega), Finset.mem_singleton]⟩
    have hden_pos : (0 : ℝ) < (δ : ℝ) * (K : ℝ) := mul_pos (by exact_mod_cast hδ) (by positivity)
    have hle_real : (δ : ℝ) * (K : ℝ) ≤ (((Finset.Icc 1 δ).biUnion (I n)).max' hne : ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_right _ (hs_pos n)).trans (Finset.le_max' _ _ hmem_top)
    rw [finsetDensity_def]
    calc (((Finset.Icc 1 δ).biUnion (I n)).card : ℝ) /
          (((Finset.Icc 1 δ).biUnion (I n)).max' hne : ℝ)
        ≤ (δ : ℝ) / ((δ : ℝ) * (K : ℝ)) :=
          div_le_div₀ (by positivity) (by exact_mod_cast hcard) hden_pos hle_real
      _ = 1 / (K : ℝ) := by
          have hδne : (δ : ℝ) ≠ 0 := by exact_mod_cast (by omega : δ ≠ 0)
          field_simp [hδne]
      _ ≤ ε := hK_inv.le
  · exact strictMono_nat_of_lt_succ fun n ↦ by dsimp only [s]; nlinarith [hp]
  · refine ⟨1 / 2, by norm_num, N, fun n hn ↦ ?_⟩
    have hsub_eq : s n - r n = (n + 1) * p := by dsimp only [r, s]; omega
    have hNle : N ≤ (n + 1) * p :=
      (hn.trans (Nat.le_succ n)).trans (Nat.le_mul_of_pos_right _ hp)
    have h1 : (s n : ℝ) ≤ 2 * (((n + 1) * p : ℕ) : ℝ) := by
      dsimp only [s]; exact_mod_cast (by omega : N + (n + 1) * p ≤ 2 * ((n + 1) * p))
    rw [hsub_eq]; linarith
  · refine ⟨1, zero_lt_one, 0, fun n _ j h₁ h₂ ↦ ?_⟩
    rw [natSetDist_eq_min_sub_max (hLt n j), one_mul]
    have hKs : s n ≤ K * s n := Nat.le_mul_of_pos_left (s n) (by omega : 0 < K)
    cases j with
    | zero =>
      rw [max'_eq_of_eq_Icc (show I n 0 = Finset.Icc 0 0 by simp [I]) le_rfl h₁,
        min'_eq_of_eq_Icc (show I n 1 = Finset.Icc (K * s n) (K * s n) by simp [I]) le_rfl h₂,
        Nat.sub_zero]
      exact_mod_cast hKs
    | succ k =>
      rw [max'_eq_of_eq_Icc ((hI_pos n (Nat.succ_ne_zero k)).trans (Finset.Icc_self _).symm)
          le_rfl h₁,
        min'_eq_of_eq_Icc ((hI_pos n (Nat.succ_ne_zero (k + 1))).trans (Finset.Icc_self _).symm)
          le_rfl h₂,
        Nat.sub_eq_of_eq_add (by ring : (k + 2) * K * s n = K * s n + (k + 1) * K * s n)]
      exact_mod_cast hKs

/-- Every constant infinite word is echoing. -/
theorem isEchoing_const {α : Type*} (a : α) : IsEchoing (fun _ : ℕ ↦ a) :=
  isEchoing_of_isEventuallyPeriodicOneSided
    (InfiniteWord.isEventuallyPeriodicOneSided_iff.2 ⟨1, Nat.zero_lt_one, 0, fun _ _ ↦ rfl⟩)

/-- The strictly increasing word `id : ℕ → ℕ` is not echoing, witnessing non-tautology of
`IsEchoing` on the nontrivial carrier `ℕ`. -/
theorem not_isEchoing_id : ¬ IsEchoing (id : ℕ → ℕ) := by
  intro h
  obtain ⟨r, s, I, hrs, h0, hInt, hLt, hcov, _, hs, _, hc₂⟩ := h 1 zero_lt_one
  obtain ⟨c₂, hc₂_pos, n₂, hn₂⟩ := hc₂
  let n : ℕ := max n₂ (Nat.ceil (1 / c₂) + 1)
  have h1c_lt : 1 / c₂ < (n : ℝ) := (Nat.le_ceil (1 / c₂)).trans_lt
    (by exact_mod_cast (by omega : Nat.ceil (1 / c₂) < n))
  have h1 : 1 < c₂ * (s n : ℝ) := by
    have hlt_sn : 1 / c₂ < (s n : ℝ) := h1c_lt.trans_le (by exact_mod_cast hs.id_le n)
    rwa [div_lt_iff₀ hc₂_pos, mul_comm] at hlt_sn
  have hdist_ge : 2 ≤ natSetDist (I n 0) (I n 1) (hInt n 0).nonempty (hInt n 1).nonempty := by
    have : (1 : ℝ) < (natSetDist (I n 0) (I n 1) (hInt n 0).nonempty (hInt n 1).nonempty : ℝ) :=
      h1.trans_le (hn₂ n (le_max_left _ _) 0 (hInt n 0).nonempty (hInt n 1).nonempty)
    have : 1 < natSetDist (I n 0) (I n 1) (hInt n 0).nonempty (hInt n 1).nonempty := by
      exact_mod_cast this
    omega
  rw [natSetDist_eq_min_sub_max (hLt n 0),
    max'_eq_of_eq_Icc ((h0 n).trans (Finset.Icc_self 0).symm) le_rfl (hInt n 0).nonempty,
    Nat.sub_zero] at hdist_ge
  change 2 ≤ (I n 1).min' (hInt n 1).nonempty at hdist_ge
  obtain ⟨j, hj1, h1_mem⟩ := hcov n 1 (by dsimp only [id]; have := hrs n; omega)
  rcases eq_or_lt_of_le hj1 with rfl | hj_gt
  · have := (I n 1).min'_le 1 h1_mem; omega
  · have := NatIntervalLt.of_chain_lt (fun k ↦ (hInt n k).nonempty) (hLt n) hj_gt
      _ ((I n 1).min'_mem (hInt n 1).nonempty) 1 h1_mem
    omega

/-- No constant word on `Fin b` is strongly echoing, witnessing non-tautology of
`IsStronglyEchoing` on `[Nontrivial (Fin 2)]` (e.g. `b = 2`, `a = 0`). -/
theorem not_isStronglyEchoing_const {b : ℕ} (a : Fin b) :
    ¬ IsStronglyEchoing (fun _ : ℕ ↦ a) := by
  intro h
  obtain ⟨_, _, I, _, _, _, _, _, _, _, _, _, _, hnv⟩ := h 1 zero_lt_one
  have halg : IsAlgebraic ℚ (2 : ℂ) :=
    ⟨Polynomial.X - Polynomial.C 2, Polynomial.X_sub_C_ne_zero 2, by simp⟩
  obtain ⟨j₀, _, _, _, hfreq⟩ := hnv (2 : ℂ) halg (by norm_num)
  obtain ⟨n, hne, _⟩ := hfreq.exists
  exact hne (by simp)

end EventuallyPeriodicAndWitnesses

/-! ### 4. The Fibonacci Word is Uniformly Strongly Echoing -/

section FibonacciWord

/-- The infinite Fibonacci word over the canonical binary alphabet `Fin 2`. -/
def fibonacciFinWord (m : ℕ) : Fin 2 :=
  if List.fibonacciWord m then 1 else 0

/-- Definitional unfolding of `fibonacciFinWord`. -/
theorem fibonacciFinWord_def (m : ℕ) :
    fibonacciFinWord m = if List.fibonacciWord m then 1 else 0 :=
  rfl

private lemma fibSubstPow_append (k : ℕ) (ω₁ ω₂ : List Bool) :
    (List.fibonacciSubst^[k]) (ω₁ ++ ω₂) =
      (List.fibonacciSubst^[k]) ω₁ ++ (List.fibonacciSubst^[k]) ω₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, List.fibonacciSubst_append]

private lemma fibSubstPow_prefix_of_prefix (k : ℕ) {ω₁ ω₂ : List Bool} (h : ω₁ <+: ω₂) :
    (List.fibonacciSubst^[k]) ω₁ <+: (List.fibonacciSubst^[k]) ω₂ := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact List.fibonacciSubst_prefix_of_prefix ih

private lemma fibSubstPow_fibonacciWordIter (m n : ℕ) :
    (List.fibonacciSubst^[m]) (List.fibonacciWordIter n) = List.fibonacciWordIter (n + m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, ← List.fibonacciWordIter_succ, add_assoc]

private lemma fibSubstPow_singleton_false (k : ℕ) :
    (List.fibonacciSubst^[k]) [false] = List.fibonacciWordIter k := by
  rw [← List.fibonacciWordIter_zero, fibSubstPow_fibonacciWordIter, Nat.zero_add]

private lemma fibSubstPow_singleton_true (k : ℕ) :
    (List.fibonacciSubst^[k + 1]) [true] = List.fibonacciWordIter k := by
  rw [Function.iterate_succ_apply, show List.fibonacciSubst [true] = [false] by simp,
    fibSubstPow_singleton_false]

private lemma fibSubstPow_nil (k : ℕ) : (List.fibonacciSubst^[k]) [] = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

private lemma two_le_fib_add_three (k : ℕ) : 2 ≤ Nat.fib (k + 3) :=
  (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono (by omega))

private lemma two_le_fib_add_four (k : ℕ) : 2 ≤ Nat.fib (k + 4) :=
  two_le_fib_add_three (k + 1)

private lemma fib_add_four_eq (k : ℕ) :
    Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) :=
  Nat.fib_add_two (n := k + 2)

private lemma fib_add_five_eq (k : ℕ) :
    Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) :=
  Nat.fib_add_two (n := k + 3)

private lemma lt_fib_add_two (k : ℕ) : k < Nat.fib (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hlt : Nat.fib (k + 2) < Nat.fib (k + 3) :=
      Nat.fib_add_two_strictMono (Nat.lt_succ_self k)
    rw [show k + 1 + 2 = k + 3 by omega]; omega

private lemma fibIter_comm_near (k : ℕ) :
    ∃ (p : List Bool) (a b : Bool), a ≠ b ∧ p.length = Nat.fib (k + 4) - 2 ∧
      List.fibonacciWordIter (k + 1) ++ List.fibonacciWordIter k = p ++ [a, b] ∧
      List.fibonacciWordIter k ++ List.fibonacciWordIter (k + 1) = p ++ [b, a] := by
  induction k with
  | zero => exact ⟨[false], true, false, by decide, by decide, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨p, a, b, hab, hlen, h1, h2⟩ := ih
    refine ⟨List.fibonacciWordIter (k + 1) ++ p, b, a, hab.symm, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_fibonacciWordIter, hlen,
        show k + 1 + 2 = k + 3 by omega, show k + 1 + 4 = k + 5 by omega]
      have := two_le_fib_add_four k
      have := fib_add_five_eq k
      omega
    · rw [List.fibonacciWordIter_add_two k, List.append_assoc, h2, ← List.append_assoc]
    · rw [List.fibonacciWordIter_add_two k, h1, ← List.append_assoc]

private def fibRevSubst (ω : List Bool) : List Bool :=
  ω.flatMap fun b ↦ if b then [false] else [true, false]

private lemma fibRevSubst_append (ω₁ ω₂ : List Bool) :
    fibRevSubst (ω₁ ++ ω₂) = fibRevSubst ω₁ ++ fibRevSubst ω₂ := by
  simp [fibRevSubst, List.flatMap_append]

private lemma cons_false_fibRevSubst (ω : List Bool) :
    false :: fibRevSubst ω = List.fibonacciSubst ω ++ [false] := by
  induction ω with
  | nil => rfl
  | cons b ω ih =>
    cases b <;> simp [fibRevSubst, List.fibonacciSubst_cons, ← ih]

private def fibPrefix (t : ℕ) : List Bool :=
  List.ofFn fun i : Fin t ↦ List.fibonacciWord i

private lemma fibPrefix_zero : fibPrefix 0 = [] := rfl

private lemma fibPrefix_succ (t : ℕ) :
    fibPrefix (t + 1) = fibPrefix t ++ [List.fibonacciWord t] := by
  rw [fibPrefix, List.ofFn_succ', List.concat_eq_append]
  simp [fibPrefix]

private lemma fibPrefix_isPrefix_iter (t : ℕ) :
    fibPrefix t <+: List.fibonacciWordIter t := by
  have ht : t ≤ Nat.fib (t + 2) := (lt_fib_add_two t).le
  have heq : (List.fibonacciWordIter t).take t = fibPrefix t := by
    refine List.ext_getElem
      (by simp [fibPrefix, List.length_fibonacciWordIter, ht]) fun i hi₁ _ ↦ ?_
    simp only [List.getElem_take, fibPrefix, List.getElem_ofFn]
    have hi_len : i < (List.fibonacciWordIter t).length := by
      simp only [List.length_take, List.length_fibonacciWordIter] at hi₁
      rw [List.length_fibonacciWordIter]; omega
    exact (List.fibonacciWord_eq_getElem hi_len).symm
  rw [← heq]; exact List.take_prefix t (List.fibonacciWordIter t)

private lemma fibSubst_fibPrefix_append_false_isPrefix (t : ℕ) :
    List.fibonacciSubst (fibPrefix t) ++ [false] <+: List.fibonacciWordIter (t + 2) := by
  have h1 : List.fibonacciSubst (fibPrefix t) ++ [false] <+:
      List.fibonacciSubst (fibPrefix (t + 1)) := by
    rw [fibPrefix_succ, List.fibonacciSubst_append]
    cases List.fibonacciWord t
    · exact ⟨[true], by simp⟩
    · exact ⟨[], by simp⟩
  have h2 : List.fibonacciSubst (fibPrefix (t + 1)) <+: List.fibonacciWordIter (t + 2) := by
    simpa only [List.fibonacciWordIter_succ] using
      List.fibonacciSubst_prefix_of_prefix (fibPrefix_isPrefix_iter (t + 1))
  exact h1.trans h2

private lemma fibIter_append_fibRevSubst_eq (k : ℕ) (ω : List Bool) :
    List.fibonacciWordIter (k + 1) ++ (List.fibonacciSubst^[k + 1]) (fibRevSubst ω) =
      (List.fibonacciSubst^[k + 2]) ω ++ List.fibonacciWordIter (k + 1) := by
  have h0 := congrArg (List.fibonacciSubst^[k + 1]) (cons_false_fibRevSubst ω)
  change (List.fibonacciSubst^[k + 1]) ([false] ++ fibRevSubst ω) =
      (List.fibonacciSubst^[k + 1]) (List.fibonacciSubst ω ++ [false]) at h0
  rwa [fibSubstPow_append, fibSubstPow_append, fibSubstPow_singleton_false,
    ← Function.iterate_succ_apply List.fibonacciSubst (k + 1)] at h0

private def fibBlockLen (k : ℕ) (b : Bool) : ℕ :=
  if b then Nat.fib (k + 3) else Nat.fib (k + 4)

private def fibBlockStart (k t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, fibBlockLen k (List.fibonacciWord i)

private lemma fibBlockStart_zero (k : ℕ) : fibBlockStart k 0 = 0 := by
  simp [fibBlockStart]

private lemma fibBlockStart_succ (k t : ℕ) :
    fibBlockStart k (t + 1) = fibBlockStart k t + fibBlockLen k (List.fibonacciWord t) := by
  simp [fibBlockStart, Finset.sum_range_succ]

private lemma length_fibSubstPow_fibPrefix (k t : ℕ) :
    ((List.fibonacciSubst^[k + 2]) (fibPrefix t)).length = fibBlockStart k t := by
  induction t with
  | zero => simp [fibPrefix_zero, fibSubstPow_nil, fibBlockStart_zero]
  | succ t ih =>
    rw [fibPrefix_succ, fibSubstPow_append, List.length_append, ih, fibBlockStart_succ]
    congr 1
    cases List.fibonacciWord t
    · rw [fibSubstPow_singleton_false, List.length_fibonacciWordIter]; simp [fibBlockLen]
    · rw [show k + 2 = (k + 1) + 1 from rfl, fibSubstPow_singleton_true,
        List.length_fibonacciWordIter]; simp [fibBlockLen]

private lemma length_fibRevSubst_fibPrefix (k t : ℕ) :
    ((List.fibonacciSubst^[k + 1]) (fibRevSubst (fibPrefix t))).length = fibBlockStart k t := by
  have hlen := congrArg List.length (fibIter_append_fibRevSubst_eq k (fibPrefix t))
  rw [List.length_append, List.length_append, length_fibSubstPow_fibPrefix] at hlen
  omega

private lemma fibBlockStart_mono_lt (k : ℕ) : StrictMono (fibBlockStart k) := by
  refine strictMono_nat_of_lt_succ fun t ↦ ?_
  rw [fibBlockStart_succ]
  have hpos : 0 < fibBlockLen k (List.fibonacciWord t) := by
    cases List.fibonacciWord t <;> simp [fibBlockLen]
  omega

private lemma fibWord_eq_fibSubstPow_getElem (k t i : ℕ) (hi : i < fibBlockStart k t) :
    List.fibonacciWord i =
      ((List.fibonacciSubst^[k + 2]) (fibPrefix t))[i]'(by
        rw [length_fibSubstPow_fibPrefix]; exact hi) := by
  have hpfx : (List.fibonacciSubst^[k + 2]) (fibPrefix t) <+:
      List.fibonacciWordIter (t + (k + 2)) := by
    rw [← fibSubstPow_fibonacciWordIter]
    exact fibSubstPow_prefix_of_prefix (k + 2) (fibPrefix_isPrefix_iter t)
  have hi_len : i < (List.fibonacciWordIter (t + (k + 2))).length :=
    lt_of_lt_of_le (by rw [length_fibSubstPow_fibPrefix]; exact hi) hpfx.length_le
  rw [List.fibonacciWord_eq_getElem hi_len, hpfx.getElem]

private lemma fibWord_shift_eq_fibRevSubst_getElem (k t i : ℕ) (hi : i < fibBlockStart k t) :
    List.fibonacciWord (i + Nat.fib (k + 3)) =
      ((List.fibonacciSubst^[k + 1]) (fibRevSubst (fibPrefix t)))[i]'(by
        rw [length_fibRevSubst_fibPrefix]; exact hi) := by
  have hpfx1 : (List.fibonacciSubst^[k + 2]) (fibPrefix t) ++ List.fibonacciWordIter (k + 1) <+:
      List.fibonacciWordIter (t + 2 + (k + 1)) := by
    rw [← fibSubstPow_fibonacciWordIter (k + 1) (t + 2)]
    have hpow := fibSubstPow_prefix_of_prefix (k + 1) (fibSubst_fibPrefix_append_false_isPrefix t)
    rwa [fibSubstPow_append, fibSubstPow_singleton_false,
      ← Function.iterate_succ_apply List.fibonacciSubst (k + 1)] at hpow
  have hpfx : List.fibonacciWordIter (k + 1) ++
      (List.fibonacciSubst^[k + 1]) (fibRevSubst (fibPrefix t)) <+:
      List.fibonacciWordIter (t + 2 + (k + 1)) := by
    rwa [fibIter_append_fibRevSubst_eq]
  have hs_len : (List.fibonacciWordIter (k + 1)).length = Nat.fib (k + 3) :=
    List.length_fibonacciWordIter (k + 1)
  have hidx_len : Nat.fib (k + 3) + i < (List.fibonacciWordIter (k + 1) ++
      (List.fibonacciSubst^[k + 1]) (fibRevSubst (fibPrefix t))).length := by
    rw [List.length_append, hs_len, length_fibRevSubst_fibPrefix]; omega
  rw [Nat.add_comm i (Nat.fib (k + 3)),
    List.fibonacciWord_eq_getElem (lt_of_lt_of_le hidx_len hpfx.length_le),
    ← hpfx.getElem hidx_len, List.getElem_append_right (by omega)]
  simp only [hs_len, Nat.add_sub_cancel_left]

private def fibFalsePos : ℕ → ℕ
  | 0 => 0
  | q + 1 =>
    if List.fibonacciWord (fibFalsePos q + 1) = false then
      fibFalsePos q + 1
    else
      fibFalsePos q + 2

private lemma fibWord_fibFalsePos (q : ℕ) : List.fibonacciWord (fibFalsePos q) = false := by
  induction q with
  | zero => exact List.fibonacciWord_zero
  | succ q _ =>
    dsimp only [fibFalsePos]
    split_ifs with h
    · exact h
    · have htrue := Bool.eq_true_of_not_eq_false h
      exact Bool.eq_false_iff.2 fun h2 ↦
        List.fibonacciWord_no_adj_true (fibFalsePos q + 1) ⟨htrue, h2⟩

private lemma fibFalsePos_step_le (q : ℕ) :
    fibFalsePos q + 1 ≤ fibFalsePos (q + 1) ∧ fibFalsePos (q + 1) ≤ fibFalsePos q + 2 := by
  dsimp only [fibFalsePos]; split_ifs <;> omega

private lemma le_fibFalsePos (q : ℕ) : q ≤ fibFalsePos q := by
  induction q with
  | zero => omega
  | succ q ih => have := (fibFalsePos_step_le q).1; omega

private lemma fibWord_eq_true_between {q t : ℕ}
    (h1 : fibFalsePos q < t) (h2 : t < fibFalsePos (q + 1)) :
    List.fibonacciWord t = true := by
  dsimp only [fibFalsePos] at h2
  split_ifs at h2 with h
  · omega
  · rw [show t = fibFalsePos q + 1 by omega]; exact Bool.eq_true_of_not_eq_false h

private lemma exists_fibFalsePos_eq_of_eq_false {t : ℕ} (ht : List.fibonacciWord t = false) :
    ∃ q : ℕ, fibFalsePos q = t := by
  have hex : ∃ m : ℕ, t < fibFalsePos m := ⟨t + 1, by have := le_fibFalsePos (t + 1); omega⟩
  classical
  let m : ℕ := Nat.find hex
  have hm_lt : t < fibFalsePos m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0] at hm_lt; change t < 0 at hm_lt; omega
  obtain ⟨q, hmq⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  rw [hmq] at hm_lt
  have hq_le : fibFalsePos q ≤ t := by
    by_contra! hgt
    exact Nat.find_min hex (show q < Nat.find hex by change q < m; omega) hgt
  rcases eq_or_lt_of_le hq_le with h_eq | h_lt
  · exact ⟨q, h_eq⟩
  · have htrue := fibWord_eq_true_between h_lt hm_lt
    rw [ht] at htrue; cases htrue

private lemma fibBlockStart_step_false (k q : ℕ) :
    fibBlockStart k (fibFalsePos (q + 1)) - fibBlockStart k (fibFalsePos q) ≤
      Nat.fib (k + 5) := by
  dsimp only [fibFalsePos]
  have hfib := fib_add_five_eq k
  split_ifs with h
  · rw [fibBlockStart_succ, show fibBlockLen k (List.fibonacciWord (fibFalsePos q)) =
      Nat.fib (k + 4) by simp [fibBlockLen, fibWord_fibFalsePos]]
    omega
  · have htrue := Bool.eq_true_of_not_eq_false h
    rw [fibBlockStart_succ, fibBlockStart_succ,
      show fibBlockLen k (List.fibonacciWord (fibFalsePos q)) = Nat.fib (k + 4) by
        simp [fibBlockLen, fibWord_fibFalsePos],
      show fibBlockLen k (List.fibonacciWord (fibFalsePos q + 1)) = Nat.fib (k + 3) by
        simp [fibBlockLen, htrue]]
    omega

private lemma fib_add_five_le_three_mul (k : ℕ) :
    Nat.fib (k + 5) ≤ 3 * Nat.fib (k + 3) := by
  have := fib_add_four_eq k
  have := fib_add_five_eq k
  have := Nat.fib_mono (show k + 2 ≤ k + 3 by omega)
  omega

private lemma fib_add_three_le_add_four_sub_two {k : ℕ} (hk : 1 ≤ k) :
    Nat.fib (k + 3) ≤ Nat.fib (k + 4) - 2 := by
  have := fib_add_four_eq k
  have := (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono (show 3 ≤ k + 2 by omega))
  omega

private lemma getElem_append_append_lt {α : Type*} (L P : List α) (x y : α)
    (r : ℕ) {i : ℕ} (hi : i = L.length + r) (hr : r < P.length) :
    (L ++ (P ++ [x, y]))[i]'(by simp; omega) = P[r] := by
  subst hi; simp [List.getElem_append_left hr]

private lemma getElem_append_append_fst {α : Type*} (L P : List α) (x y : α)
    {i : ℕ} (hi : i = L.length + P.length) :
    (L ++ (P ++ [x, y]))[i]'(by simp; omega) = x := by
  subst hi; simp

private lemma getElem_append_append_snd {α : Type*} (L P : List α) (x y : α)
    {i : ℕ} (hi : i = L.length + (P.length + 1)) :
    (L ++ (P ++ [x, y]))[i]'(by simp; omega) = y := by
  subst hi
  simp [List.getElem_append_right (Nat.le_succ _), show P.length + 1 - P.length = 1 by omega]

private lemma fibWord_block_false_L1 (k t : ℕ) (ht : List.fibonacciWord t = false)
    (p : List Bool) (a b : Bool)
    (hp1 : List.fibonacciWordIter (k + 1) ++ List.fibonacciWordIter k = p ++ [a, b]) :
    (List.fibonacciSubst^[k + 2]) (fibPrefix (t + 1)) =
      (List.fibonacciSubst^[k + 2]) (fibPrefix t) ++ (p ++ [a, b]) := by
  rw [fibPrefix_succ, fibSubstPow_append, show (List.fibonacciSubst^[k + 2])
      [List.fibonacciWord t] = List.fibonacciWordIter (k + 1) ++ List.fibonacciWordIter k by
    rw [ht, fibSubstPow_singleton_false, List.fibonacciWordIter_add_two], hp1]

private lemma fibWord_block_false_L2 (k t : ℕ) (ht : List.fibonacciWord t = false)
    (p : List Bool) (a b : Bool)
    (hp2 : List.fibonacciWordIter k ++ List.fibonacciWordIter (k + 1) = p ++ [b, a]) :
    (List.fibonacciSubst^[k + 1]) (fibRevSubst (fibPrefix (t + 1))) =
      (List.fibonacciSubst^[k + 1]) (fibRevSubst (fibPrefix t)) ++ (p ++ [b, a]) := by
  rw [fibPrefix_succ, fibRevSubst_append, fibSubstPow_append,
    show fibRevSubst [List.fibonacciWord t] = [true, false] by simp [fibRevSubst, ht],
    show [true, false] = [true] ++ [false] by rfl, fibSubstPow_append,
    fibSubstPow_singleton_true, fibSubstPow_singleton_false, hp2]

private lemma fibWord_block_false_vals (k t : ℕ) (ht : List.fibonacciWord t = false) :
    ∃ a b : Bool, a ≠ b ∧
      (∀ r < Nat.fib (k + 4) - 2,
        List.fibonacciWord (fibBlockStart k t + r) =
          List.fibonacciWord (fibBlockStart k t + r + Nat.fib (k + 3))) ∧
      List.fibonacciWord (fibBlockStart k t + (Nat.fib (k + 4) - 2)) = a ∧
      List.fibonacciWord (fibBlockStart k t + (Nat.fib (k + 4) - 2) + Nat.fib (k + 3)) = b ∧
      List.fibonacciWord (fibBlockStart k t + (Nat.fib (k + 4) - 1)) = b ∧
      List.fibonacciWord (fibBlockStart k t + (Nat.fib (k + 4) - 1) + Nat.fib (k + 3)) = a := by
  obtain ⟨p, a, b, hab, hp_len, hp1, hp2⟩ := fibIter_comm_near k
  have h24 := two_le_fib_add_four k
  have hlen_succ : fibBlockStart k (t + 1) = fibBlockStart k t + Nat.fib (k + 4) := by
    rw [fibBlockStart_succ]; simp [fibBlockLen, ht]
  have hL1 := fibWord_block_false_L1 k t ht p a b hp1
  have hL2 := fibWord_block_false_L2 k t ht p a b hp2
  have hlen1 := length_fibSubstPow_fibPrefix k t
  have hlen2 := length_fibRevSubst_fibPrefix k t
  refine ⟨a, b, hab, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have hi_lt : fibBlockStart k t + r < fibBlockStart k (t + 1) := by omega
    rw [fibWord_eq_fibSubstPow_getElem k (t + 1) _ hi_lt,
      fibWord_shift_eq_fibRevSubst_getElem k (t + 1) _ hi_lt]
    simp only [hL1, hL2]
    rw [getElem_append_append_lt _ p a b r (by omega) (by omega),
      getElem_append_append_lt _ p b a r (by omega) (by omega)]
  · rw [fibWord_eq_fibSubstPow_getElem k (t + 1) _ (by omega)]; simp only [hL1]
    exact getElem_append_append_fst _ p a b (by omega)
  · rw [fibWord_shift_eq_fibRevSubst_getElem k (t + 1) _ (by omega)]; simp only [hL2]
    exact getElem_append_append_fst _ p b a (by omega)
  · rw [fibWord_eq_fibSubstPow_getElem k (t + 1) _ (by omega)]; simp only [hL1]
    exact getElem_append_append_snd _ p a b (by omega)
  · rw [fibWord_shift_eq_fibRevSubst_getElem k (t + 1) _ (by omega)]; simp only [hL2]
    exact getElem_append_append_snd _ p b a (by omega)

private lemma fibWord_block_true_eq (k t r : ℕ)
    (ht : List.fibonacciWord t = true) (hr : r < Nat.fib (k + 3)) :
    List.fibonacciWord (fibBlockStart k t + r) =
      List.fibonacciWord (fibBlockStart k t + r + Nat.fib (k + 3)) := by
  have hi_lt : fibBlockStart k t + r < fibBlockStart k (t + 1) := by
    rw [fibBlockStart_succ]; simp [fibBlockLen, ht]; omega
  rw [fibWord_eq_fibSubstPow_getElem k (t + 1) _ hi_lt,
    fibWord_shift_eq_fibRevSubst_getElem k (t + 1) _ hi_lt]
  have hL1 : (List.fibonacciSubst^[k + 2]) (fibPrefix (t + 1)) =
      (List.fibonacciSubst^[k + 2]) (fibPrefix t) ++ List.fibonacciWordIter (k + 1) := by
    rw [fibPrefix_succ, fibSubstPow_append, ht, show k + 2 = (k + 1) + 1 from rfl,
      fibSubstPow_singleton_true]
  have hL2 : (List.fibonacciSubst^[k + 1]) (fibRevSubst (fibPrefix (t + 1))) =
      (List.fibonacciSubst^[k + 1]) (fibRevSubst (fibPrefix t)) ++
        List.fibonacciWordIter (k + 1) := by
    rw [fibPrefix_succ, fibRevSubst_append, fibSubstPow_append,
      show fibRevSubst [List.fibonacciWord t] = [false] by simp [fibRevSubst, ht],
      fibSubstPow_singleton_false]
  have hlen1 := length_fibSubstPow_fibPrefix k t
  have hlen2 := length_fibRevSubst_fibPrefix k t
  simp only [hL1, hL2]
  rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
  simp only [hlen1, hlen2, Nat.add_sub_cancel_left]

private def fibEchoInterval (m₀ n : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | q + 1 =>
    let p := fibBlockStart (m₀ + n) (fibFalsePos q) + (Nat.fib (m₀ + n + 4) - 2)
    Finset.Icc p (p + 1)

private lemma fibEchoInterval_isNatInterval (m₀ n j : ℕ) :
    IsNatInterval (fibEchoInterval m₀ n j) := by
  cases j with
  | zero => exact isNatInterval_singleton 0
  | succ q => exact isNatInterval_Icc (Nat.le_succ _)

private lemma fibEchoInterval_zero_max' (m₀ n : ℕ)
    (h : (fibEchoInterval m₀ n 0).Nonempty) : (fibEchoInterval m₀ n 0).max' h = 0 :=
  max'_eq_of_eq_Icc (show fibEchoInterval m₀ n 0 = Finset.Icc 0 0 by rfl) le_rfl h

private lemma fibEchoInterval_succ_min' (m₀ n q : ℕ)
    (h : (fibEchoInterval m₀ n (q + 1)).Nonempty) :
    (fibEchoInterval m₀ n (q + 1)).min' h =
      fibBlockStart (m₀ + n) (fibFalsePos q) + (Nat.fib (m₀ + n + 4) - 2) :=
  min'_eq_of_eq_Icc rfl (Nat.le_succ _) h

private lemma fibEchoInterval_succ_max' (m₀ n q : ℕ)
    (h : (fibEchoInterval m₀ n (q + 1)).Nonempty) :
    (fibEchoInterval m₀ n (q + 1)).max' h =
      fibBlockStart (m₀ + n) (fibFalsePos q) + (Nat.fib (m₀ + n + 4) - 2) + 1 :=
  max'_eq_of_eq_Icc rfl (Nat.le_succ _) h

private lemma fibEchoInterval_gap_lo {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (n j : ℕ) :
    Nat.fib (m₀ + n + 3) ≤
      (fibEchoInterval m₀ n (j + 1)).min' (fibEchoInterval_isNatInterval m₀ n (j + 1)).nonempty -
        (fibEchoInterval m₀ n j).max' (fibEchoInterval_isNatInterval m₀ n j).nonempty := by
  have h24 := two_le_fib_add_four (m₀ + n)
  have hlo := fib_add_three_le_add_four_sub_two (show 1 ≤ m₀ + n by omega)
  cases j with
  | zero =>
    rw [fibEchoInterval_zero_max', fibEchoInterval_succ_min']
    change fibBlockStart (m₀ + n) 0 + (Nat.fib (m₀ + n + 4) - 2) - 0 ≥ _
    rw [fibBlockStart_zero, Nat.zero_add, Nat.sub_zero]; exact hlo
  | succ q =>
    rw [fibEchoInterval_succ_max', fibEchoInterval_succ_min']
    have hle_bs := (fibBlockStart_mono_lt (m₀ + n)).monotone (fibFalsePos_step_le q).1
    have hsucc : fibBlockStart (m₀ + n) (fibFalsePos q + 1) =
        fibBlockStart (m₀ + n) (fibFalsePos q) + Nat.fib (m₀ + n + 4) := by
      rw [fibBlockStart_succ]; simp [fibBlockLen, fibWord_fibFalsePos]
    omega

private lemma fibEchoInterval_lt {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (n j : ℕ) :
    NatIntervalLt (fibEchoInterval m₀ n j) (fibEchoInterval m₀ n (j + 1)) := by
  rw [natIntervalLt_iff_max_lt_min (fibEchoInterval_isNatInterval m₀ n j).nonempty
    (fibEchoInterval_isNatInterval m₀ n (j + 1)).nonempty]
  have := fibEchoInterval_gap_lo hm₀ n j
  have := two_le_fib_add_three (m₀ + n)
  omega

private lemma fibEchoInterval_dist_lo {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (n j : ℕ)
    (h₁ : (fibEchoInterval m₀ n j).Nonempty)
    (h₂ : (fibEchoInterval m₀ n (j + 1)).Nonempty) :
    Nat.fib (m₀ + n + 3) ≤
      natSetDist (fibEchoInterval m₀ n j) (fibEchoInterval m₀ n (j + 1)) h₁ h₂ := by
  simpa [natSetDist_eq_min_sub_max (fibEchoInterval_lt hm₀ n j)] using
    fibEchoInterval_gap_lo hm₀ n j

private lemma fibEchoInterval_dist_hi {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (n j : ℕ)
    (h₁ : (fibEchoInterval m₀ n j).Nonempty)
    (h₂ : (fibEchoInterval m₀ n (j + 1)).Nonempty) :
    natSetDist (fibEchoInterval m₀ n j) (fibEchoInterval m₀ n (j + 1)) h₁ h₂ ≤
      3 * Nat.fib (m₀ + n + 3) := by
  rw [natSetDist_eq_min_sub_max (fibEchoInterval_lt hm₀ n j)]
  have h24 := two_le_fib_add_four (m₀ + n)
  have h35 := fib_add_five_le_three_mul (m₀ + n)
  cases j with
  | zero =>
    rw [fibEchoInterval_zero_max', fibEchoInterval_succ_min']
    change fibBlockStart (m₀ + n) 0 + (Nat.fib (m₀ + n + 4) - 2) - 0 ≤ _
    rw [fibBlockStart_zero, Nat.zero_add, Nat.sub_zero]
    have := Nat.fib_mono (show m₀ + n + 4 ≤ m₀ + n + 5 by omega); omega
  | succ q =>
    rw [fibEchoInterval_succ_max', fibEchoInterval_succ_min']
    have := fibBlockStart_step_false (m₀ + n) q; omega

private lemma fibEchoInterval_covering (m₀ n i : ℕ)
    (hne : fibonacciFinWord (i + Nat.fib (m₀ + n + 3)) ≠ fibonacciFinWord i) :
    ∃ j : ℕ, 1 ≤ j ∧ i ∈ fibEchoInterval m₀ n j := by
  have hne_bool : List.fibonacciWord (i + Nat.fib (m₀ + n + 3)) ≠ List.fibonacciWord i :=
    fun heq ↦ hne (by simp [fibonacciFinWord, heq])
  have hex : ∃ t : ℕ, i < fibBlockStart (m₀ + n) (t + 1) := by
    refine ⟨i, ?_⟩
    have hid : i + 1 ≤ fibBlockStart (m₀ + n) (i + 1) :=
      (fibBlockStart_mono_lt (m₀ + n)).id_le (i + 1)
    omega
  classical
  let t : ℕ := Nat.find hex
  have ht_lt : i < fibBlockStart (m₀ + n) (t + 1) := Nat.find_spec hex
  have ht_le : fibBlockStart (m₀ + n) t ≤ i := by
    by_cases ht0 : t = 0
    · simp [ht0, fibBlockStart_zero]
    · obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero ht0
      by_contra! hlt_prev
      rw [ht'] at hlt_prev
      exact Nat.find_min hex (show t' < Nat.find hex by change t' < t; omega) hlt_prev
  let off : ℕ := i - fibBlockStart (m₀ + n) t
  have hi_eq : i = fibBlockStart (m₀ + n) t + off := by omega
  cases hw : List.fibonacciWord t with
  | true =>
    exfalso; apply hne_bool
    have hoff_lt : off < Nat.fib (m₀ + n + 3) := by
      rw [fibBlockStart_succ] at ht_lt; simp [fibBlockLen, hw] at ht_lt; omega
    rw [hi_eq]; exact (fibWord_block_true_eq (m₀ + n) t off hw hoff_lt).symm
  | false =>
    obtain ⟨q, hq⟩ := exists_fibFalsePos_eq_of_eq_false hw
    rw [← hq] at hw hi_eq ht_lt ht_le
    obtain ⟨_, _, _, heq_lt, _, _, _, _⟩ := fibWord_block_false_vals (m₀ + n) (fibFalsePos q) hw
    have hoff_lt : off < Nat.fib (m₀ + n + 4) := by
      rw [fibBlockStart_succ] at ht_lt; simp [fibBlockLen, hw] at ht_lt; omega
    have hoff_ge : Nat.fib (m₀ + n + 4) - 2 ≤ off := by
      by_contra! hlt_off
      exact hne_bool (by rw [hi_eq]; exact (heq_lt off hlt_off).symm)
    refine ⟨q + 1, by omega, ?_⟩
    change i ∈ Finset.Icc _ _
    have := two_le_fib_add_four (m₀ + n)
    rw [Finset.mem_Icc]; omega

private lemma fibEchoInterval_density {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {ε : ℝ} (hε : 0 < ε)
    (hm₀_bound : 2 ≤ ε * (Nat.fib (m₀ + 3) : ℝ))
    {δ : ℕ} (hδ : 1 ≤ δ) (n : ℕ)
    (hne : ((Finset.Icc 1 δ).biUnion (fibEchoInterval m₀ n)).Nonempty) :
    finsetDensity ((Finset.Icc 1 δ).biUnion (fibEchoInterval m₀ n)) hne ≤ ε := by
  have hInt := fibEchoInterval_isNatInterval m₀ n
  have hcard : ((Finset.Icc 1 δ).biUnion (fibEchoInterval m₀ n)).card ≤ 2 * δ := by
    have h1 : ((Finset.Icc 1 δ).biUnion (fibEchoInterval m₀ n)).card ≤
        ∑ j ∈ Finset.Icc 1 δ, (fibEchoInterval m₀ n j).card := Finset.card_biUnion_le
    have h2 : ∑ j ∈ Finset.Icc 1 δ, (fibEchoInterval m₀ n j).card ≤
        ∑ _j ∈ Finset.Icc 1 δ, 2 := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      change (Finset.Icc _ _).card ≤ 2
      rw [Nat.card_Icc]; omega
    exact h1.trans (h2.trans_eq (by simp [Nat.card_Icc]; ring))
  have hmax_ge : δ * Nat.fib (m₀ + n + 3) ≤
      ((Finset.Icc 1 δ).biUnion (fibEchoInterval m₀ n)).max' hne := by
    rw [max'_biUnion_Icc_one_eq_max' (fun j ↦ (hInt j).nonempty) (fibEchoInterval_lt hm₀ n) hδ hne]
    have hchain : ∀ m : ℕ, 1 ≤ m →
        m * Nat.fib (m₀ + n + 3) ≤ (fibEchoInterval m₀ n m).max' (hInt m).nonempty := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        rw [Nat.one_mul]
        have hdist := fibEchoInterval_dist_lo hm₀ n 0 (hInt 0).nonempty (hInt 1).nonempty
        rw [natSetDist_eq_min_sub_max (fibEchoInterval_lt hm₀ n 0),
          fibEchoInterval_zero_max'] at hdist
        change Nat.fib (m₀ + n + 3) ≤ (fibEchoInterval m₀ n 1).min' (hInt 1).nonempty at hdist
        have := (fibEchoInterval m₀ n 1).min'_le _
          ((fibEchoInterval m₀ n 1).max'_mem (hInt 1).nonempty)
        omega
      | succ m _ ih =>
        have hdist := fibEchoInterval_dist_lo hm₀ n m (hInt m).nonempty (hInt (m + 1)).nonempty
        rw [natSetDist_eq_min_sub_max (fibEchoInterval_lt hm₀ n m)] at hdist
        have hlt := (natIntervalLt_iff_max_lt_min (hInt m).nonempty
          (hInt (m + 1)).nonempty).1 (fibEchoInterval_lt hm₀ n m)
        have := (fibEchoInterval m₀ n (m + 1)).min'_le _
          ((fibEchoInterval m₀ n (m + 1)).max'_mem (hInt (m + 1)).nonempty)
        have hmul : (m + 1) * Nat.fib (m₀ + n + 3) =
            m * Nat.fib (m₀ + n + 3) + Nat.fib (m₀ + n + 3) := by ring
        omega
    exact hchain δ hδ
  have hs_ge : Nat.fib (m₀ + 3) ≤ Nat.fib (m₀ + n + 3) := Nat.fib_mono (by omega)
  have hsn_pos : (0 : ℝ) < (Nat.fib (m₀ + n + 3) : ℝ) := by
    exact_mod_cast (by have := two_le_fib_add_three (m₀ + n); omega : 0 < Nat.fib (m₀ + n + 3))
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  rw [finsetDensity_def]
  calc (((Finset.Icc 1 δ).biUnion (fibEchoInterval m₀ n)).card : ℝ) /
        (((Finset.Icc 1 δ).biUnion (fibEchoInterval m₀ n)).max' hne : ℝ)
      ≤ (2 * (δ : ℝ)) / ((δ : ℝ) * (Nat.fib (m₀ + n + 3) : ℝ)) :=
        div_le_div₀ (by positivity) (by exact_mod_cast hcard) (mul_pos hδ_pos hsn_pos)
          (by exact_mod_cast hmax_ge)
    _ = 2 / (Nat.fib (m₀ + n + 3) : ℝ) := by field_simp [hδ_pos.ne']
    _ ≤ ε := by
        rw [div_le_iff₀ hsn_pos]
        exact hm₀_bound.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hs_ge) hε.le)

private lemma fibEchoInterval_nonvanishing {m₀ : ℕ} {β : ℂ} (hβ : 1 < ‖β‖) (n q : ℕ) :
    ∑ i ∈ fibEchoInterval m₀ n (q + 1),
      (((fibonacciFinWord (i + Nat.fib (m₀ + n + 3)) : ℕ) : ℂ) -
        ((fibonacciFinWord i : ℕ) : ℂ)) * (β ^ i)⁻¹ ≠ 0 := by
  have hβ0 : β ≠ 0 := by intro h0; rw [h0, norm_zero] at hβ; linarith
  have hβ1 : β - 1 ≠ 0 := by
    intro h1; have h := sub_eq_zero.1 h1; rw [h, norm_one] at hβ; exact lt_irrefl _ hβ
  let p : ℕ := fibBlockStart (m₀ + n) (fibFalsePos q) + (Nat.fib (m₀ + n + 4) - 2)
  have hI : fibEchoInterval m₀ n (q + 1) = {p, p + 1} := by
    change Finset.Icc p (p + 1) = {p, p + 1}
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hI, Finset.sum_pair (by omega : p ≠ p + 1)]
  obtain ⟨a, b, hab, _, ha, hb, hb', ha'⟩ :=
    fibWord_block_false_vals (m₀ + n) (fibFalsePos q) (fibWord_fibFalsePos q)
  have h24 := two_le_fib_add_four (m₀ + n)
  have hp1_eq : p + 1 = fibBlockStart (m₀ + n) (fibFalsePos q) + (Nat.fib (m₀ + n + 4) - 1) := by
    dsimp only [p]; omega
  have hw0 : List.fibonacciWord p = a := ha
  have hw0s : List.fibonacciWord (p + Nat.fib (m₀ + n + 3)) = b := hb
  have hw1 : List.fibonacciWord (p + 1) = b := by rw [hp1_eq]; exact hb'
  have hw1s : List.fibonacciWord (p + 1 + Nat.fib (m₀ + n + 3)) = a := by rw [hp1_eq]; exact ha'
  let d : ℂ := (if b then (1 : ℂ) else 0) - (if a then (1 : ℂ) else 0)
  have hd_ne : d ≠ 0 := by cases a <;> cases b <;> simp_all [d]
  have hterm0 : (((fibonacciFinWord (p + Nat.fib (m₀ + n + 3)) : ℕ) : ℂ) -
      ((fibonacciFinWord p : ℕ) : ℂ)) = d := by
    cases a <;> cases b <;> simp_all [fibonacciFinWord, d]
  have hterm1 : (((fibonacciFinWord (p + 1 + Nat.fib (m₀ + n + 3)) : ℕ) : ℂ) -
      ((fibonacciFinWord (p + 1) : ℕ) : ℂ)) = -d := by
    cases a <;> cases b <;> simp_all [fibonacciFinWord, d]
  rw [hterm0, hterm1, show d * (β ^ p)⁻¹ + -d * (β ^ (p + 1))⁻¹ =
    d * (β ^ (p + 1))⁻¹ * (β - 1) by rw [pow_succ]; field_simp [hβ0]; ring]
  exact mul_ne_zero (mul_ne_zero hd_ne (inv_ne_zero (pow_ne_zero _ hβ0))) hβ1

/-- The infinite Fibonacci word over `Fin 2` is uniformly strongly echoing. -/
theorem isStronglyEchoingUniform_fibonacciFinWord :
    IsStronglyEchoingUniform fibonacciFinWord := by
  intro ε hε
  let m₀ : ℕ := Nat.ceil (2 / ε) + 1
  have hm₀1 : 1 ≤ m₀ := by omega
  have hm₀_bound : 2 ≤ ε * (Nat.fib (m₀ + 3) : ℝ) := by
    have h1 : 2 / ε ≤ (m₀ : ℝ) := (Nat.le_ceil (2 / ε)).trans
      (by exact_mod_cast (by omega : Nat.ceil (2 / ε) ≤ m₀))
    have h2 : m₀ ≤ Nat.fib (m₀ + 3) := (Nat.le_succ m₀).trans (lt_fib_add_two (m₀ + 1)).le
    have h3 : 2 / ε ≤ (Nat.fib (m₀ + 3) : ℝ) := h1.trans (by exact_mod_cast h2)
    rw [div_le_iff₀ hε] at h3; linarith
  let r : ℕ → ℕ := fun _ ↦ 0
  let s : ℕ → ℕ := fun n ↦ Nat.fib (m₀ + n + 3)
  let I : ℕ → ℕ → Finset ℕ := fibEchoInterval m₀
  refine ⟨r, s, I, ?_, ?_, fibEchoInterval_isNatInterval m₀, fibEchoInterval_lt hm₀1, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro n; have := two_le_fib_add_three (m₀ + n); dsimp only [r, s]; omega
  · intro n; rfl
  · intro n i hne; exact fibEchoInterval_covering m₀ n i (by simpa [r, s] using hne)
  · exact ⟨1, le_rfl, 0, fun δ hδ n _ hne ↦ fibEchoInterval_density hm₀1 hε hm₀_bound hδ n hne⟩
  · exact strictMono_nat_of_lt_succ fun n ↦
      Nat.fib_add_two_strictMono (Nat.lt_succ_self (m₀ + n + 1))
  · exact ⟨1, zero_lt_one, 0, fun n _ ↦ by simp [r]⟩
  · exact ⟨1, zero_lt_one, 0, fun n _ j h₁ h₂ ↦ by
      rw [one_mul]; exact_mod_cast fibEchoInterval_dist_lo hm₀1 n j h₁ h₂⟩
  · exact ⟨3, by norm_num, 0, fun n _ j h₁ h₂ ↦ by
      exact_mod_cast fibEchoInterval_dist_hi hm₀1 n j h₁ h₂⟩
  · intro β _ hβ
    exact ⟨1, 2, le_rfl, by omega, fun n ↦
      ⟨by simpa [r, s] using fibEchoInterval_nonvanishing (m₀ := m₀) hβ n 0,
       by simpa [r, s] using fibEchoInterval_nonvanishing (m₀ := m₀) hβ n 1⟩⟩

/-- The infinite Fibonacci word over `Fin 2` is strongly echoing. -/
theorem isStronglyEchoing_fibonacciFinWord : IsStronglyEchoing fibonacciFinWord :=
  isStronglyEchoingUniform_fibonacciFinWord.isStronglyEchoing

/-- The infinite Fibonacci word over `Fin 2` is echoing. -/
theorem isEchoing_fibonacciFinWord : IsEchoing fibonacciFinWord :=
  isStronglyEchoing_fibonacciFinWord.isEchoing

end FibonacciWord

end Papers.arxiv_2405_05279
