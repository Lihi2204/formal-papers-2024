module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Evetts, Maarten Lathouwers, "Twisted
   conjugacy growth series of virtually abelian groups", arXiv:2410.18753,
   https://arxiv.org/abs/2410.18753, DOI: https://doi.org/10.1112/blms.70165. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18753.CosetReps
public import PaperLib.Combinatorics.LatticePolytope.PolyhedralGrowth
public import PaperLib.RingTheory.PowerSeries.NRational

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Dedup

/-!
# Minimal-Weight Representative Languages and Polyhedral Structure of `C(π)`

This module formalizes the end of Section 3 and the polyhedral setup of Section 4 of Evetts and
Lathouwers, *Twisted conjugacy growth series of virtually abelian groups* (`arXiv:2410.18753`),
entirely under standard Lean axioms:

- **Proposition 3.19 (`counterexample_prop_constructing_language`, `constructingLanguageSet`,
  `constructingLanguageNRational`)**: A concrete counterexample on `ℤ` showing that selecting a
  unique word per tuple requires pairwise disjointness across distinct tuples, followed by the
  repaired constructive selection language and its `ℕ`-rational ball growth series.
- **Section 4 computable subgroups and transversal conjugation (`twistedSubgroupMatrix`,
  `twistedSubgroupGens`, `twistedConjTransNF`)**: Explicit matrix generators for `H(t)` and normal
  forms for `t_j t_t φ(t_j)⁻¹`.
- **Definition 4.6 and Lemmas 4.7–4.8 (`IsPermissible`, `permissibleTuples`, `tupleCSet`,
  `mem_tupleCSet_iff_twistedConj`, `classWeight_of_mem_tupleCSet`, `exists_tupleCSet_of_elem`,
  `tupleCSet_unique_of_same_coset_family`, `tupleCDesc`, `toSet_tupleCDesc`)**: Permissible
  `D`-tuples of patterns, coordinate sets `C(π)` of unique coset representatives realizing twisted
  conjugacy class weights, and their computable polyhedral descriptions.
-/

public section

namespace Papers.arxiv_2410_18753

/-! ### Part 1: Proposition 3.19 — Counterexample and Repaired Selection Language -/

section CounterexampleProp310

private def intSymCoord : GenTransSymbol 1 1 → ℤ
  | .basisPos _ => 1
  | .basisNeg _ => -1
  | .trans _ => 0

private def intPresentation : VirtuallyAbelianPresentation where
  rank := 1
  index := 1
  indexPos := Nat.zero_lt_one
  mulTable a b := ⟨fun _ ↦ intSymCoord a + intSymCoord b, 0⟩
  endoTable a := ⟨fun _ ↦ intSymCoord a, 0⟩
  numGens := 2
  genWords i := if i.1 = 0 then [.basisPos 0] else [.basisNeg 0]
  genWeights _ := 1

private def intSubgroupTransversal : SubgroupTransversal (Multiplicative ℤ) 1 1 where
  indexPos := Nat.zero_lt_one
  subgroup := ⊤
  normal := inferInstance
  fullyCharacteristic := (isFullyCharacteristic_iff _).mpr fun _ _ _ ↦ trivial
  basisEquiv :=
    { toFun := fun x ↦ Multiplicative.ofAdd (fun _ : Fin 1 ↦ Multiplicative.toAdd x.1)
      invFun := fun v ↦ ⟨Multiplicative.ofAdd (Multiplicative.toAdd v 0), trivial⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun v ↦ by
        apply Multiplicative.toAdd.injective
        funext i; fin_cases i; rfl
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        funext i; rfl }
  trans _ := 1
  trans_zero := rfl
  unique_decomp g := by
    refine ⟨(fun _ ↦ Multiplicative.toAdd g, 0), ?_, ?_⟩
    · change g = Multiplicative.ofAdd (Multiplicative.toAdd g) * 1
      simp
    · rintro ⟨v, j⟩ hg
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      change g = Multiplicative.ofAdd (v 0) * 1 at hg
      rw [mul_one] at hg
      have hv : v = fun _ ↦ Multiplicative.toAdd g := by
        funext i; fin_cases i
        simpa using congrArg Multiplicative.toAdd hg.symm
      exact Prod.ext hv rfl

private theorem intSubgroupTransversal_evalCoords (v : Fin 1 → ℤ) :
    intSubgroupTransversal.evalCoords v = Multiplicative.ofAdd (v 0) := by
  rw [SubgroupTransversal.evalCoords_apply]; rfl

private theorem intSubgroupTransversal_evalNF (w : NormalFormWord 1 1) :
    intSubgroupTransversal.evalNF w = Multiplicative.ofAdd (w.coords 0) := by
  rw [SubgroupTransversal.evalNF_apply, intSubgroupTransversal_evalCoords]
  change Multiplicative.ofAdd (w.coords 0) * 1 = _
  rw [mul_one]

private theorem intSubgroupTransversal_evalSymbol (s : GenTransSymbol 1 1) :
    intSubgroupTransversal.evalSymbol s = Multiplicative.ofAdd (intSymCoord s) := by
  cases s with
  | basisPos i =>
    fin_cases i
    rw [SubgroupTransversal.evalSymbol_basisPos, intSubgroupTransversal_evalCoords]; rfl
  | basisNeg i =>
    fin_cases i
    rw [SubgroupTransversal.evalSymbol_basisNeg, intSubgroupTransversal_evalCoords]; rfl
  | trans j =>
    rw [SubgroupTransversal.evalSymbol_trans]; rfl

private def intGenFinset : Finset (Multiplicative ℤ) :=
  {Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (-1 : ℤ)}

private theorem intGenFinset_closure :
    Submonoid.closure (intGenFinset : Set (Multiplicative ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Submonoid.closure (intGenFinset : Set _) :=
    Submonoid.subset_closure (by simp [intGenFinset])
  have hm1 : Multiplicative.ofAdd (-1 : ℤ) ∈ Submonoid.closure (intGenFinset : Set _) :=
    Submonoid.subset_closure (by simp [intGenFinset])
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, Multiplicative.ofAdd z = g := ⟨Multiplicative.toAdd g, rfl⟩
  cases z with
  | ofNat n =>
    have hpow : Multiplicative.ofAdd (n : ℤ) = (Multiplicative.ofAdd (1 : ℤ)) ^ n := by
      rw [← ofAdd_nsmul]; simp
    change Multiplicative.ofAdd (n : ℤ) ∈ _
    rw [hpow]; exact Submonoid.pow_mem _ h1 n
  | negSucc n =>
    have hpow : Multiplicative.ofAdd (Int.negSucc n) =
        (Multiplicative.ofAdd (-1 : ℤ)) ^ (n + 1) := by
      rw [← ofAdd_nsmul]; congr 1
      simp [Int.negSucc_eq]
    rw [hpow]; exact Submonoid.pow_mem _ hm1 (n + 1)

private def intRealizes :
    Realizes intPresentation (Multiplicative ℤ) (MonoidHom.id _) intGenFinset (fun _ ↦ 1) where
  decomp := intSubgroupTransversal
  mulTable_eq a b := by
    dsimp only [intPresentation] at a b ⊢
    rw [intSubgroupTransversal_evalNF, intSubgroupTransversal_evalSymbol,
      intSubgroupTransversal_evalSymbol]; rfl
  endoTable_eq a := by
    dsimp only [intPresentation] at a ⊢
    rw [intSubgroupTransversal_evalNF, intSubgroupTransversal_evalSymbol]; rfl
  genWords_mem i := by
    fin_cases i
    · change intSubgroupTransversal.evalSymbolList [.basisPos 0] ∈ intGenFinset
      rw [SubgroupTransversal.evalSymbolList_cons, SubgroupTransversal.evalSymbolList_nil,
        mul_one, intSubgroupTransversal_evalSymbol]
      simp [intGenFinset, intSymCoord]
    · change intSubgroupTransversal.evalSymbolList [.basisNeg 0] ∈ intGenFinset
      rw [SubgroupTransversal.evalSymbolList_cons, SubgroupTransversal.evalSymbolList_nil,
        mul_one, intSubgroupTransversal_evalSymbol]
      simp [intGenFinset, intSymCoord]
  genWords_surj s := by
    have hs : s.1 = Multiplicative.ofAdd (1 : ℤ) ∨ s.1 = Multiplicative.ofAdd (-1 : ℤ) := by
      simpa [intGenFinset] using s.2
    rcases hs with h | h
    · refine ⟨⟨0, Nat.zero_lt_two⟩, ?_⟩
      change intSubgroupTransversal.evalSymbolList [.basisPos 0] = s.1
      rw [SubgroupTransversal.evalSymbolList_cons, SubgroupTransversal.evalSymbolList_nil,
        mul_one, intSubgroupTransversal_evalSymbol]; exact h.symm
    · refine ⟨⟨1, Nat.one_lt_two⟩, ?_⟩
      change intSubgroupTransversal.evalSymbolList [.basisNeg 0] = s.1
      rw [SubgroupTransversal.evalSymbolList_cons, SubgroupTransversal.evalSymbolList_nil,
        mul_one, intSubgroupTransversal_evalSymbol]; exact h.symm
  genWeights_eq _ := rfl

private theorem intPresentation_extGenWeight_eq_one {u : NormalFormWord 1 1}
    (hu : u ∈ intPresentation.extGenList) :
    (intPresentation.extGenWeight u : ℕ) = 1 := by
  rw [intRealizes.extGenWeight_eq hu]
  obtain ⟨w, h1, h2, hne, heval⟩ := (intRealizes.mem_extGenList_iff_wordEval u).mp hu
  have hidx : intPresentation.index = 1 := rfl
  have hlen : w.length = 1 := by omega
  cases w with
  | nil => simp at hlen
  | cons s t =>
    have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst ht
    have hle : elemWeight intGenFinset (fun _ ↦ 1) (intRealizes.decomp.evalNF u) ≤ 1 := by
      have := elemWeight_le_wordWeight (S := intGenFinset) (fun _ ↦ 1) (w := [s]) heval.symm
      simpa [wordWeight_singleton] using this
    have hpos : 0 < elemWeight intGenFinset (fun _ ↦ 1) (intRealizes.decomp.evalNF u) := by
      by_contra h0
      have hz : elemWeight intGenFinset (fun _ ↦ 1) (intRealizes.decomp.evalNF u) = 0 := by omega
      exact hne
        (heval.symm.trans ((elemWeight_eq_zero_iff (fun _ ↦ 1) intGenFinset_closure _).mp hz))
    omega

/-- Counterexample showing that selecting a unique minimal-weight word per tuple fails without
pairwise disjointness
across distinct tuples: on `G = ℤ` with generating set `{±1}` and unit weights, the 3-element
polyhedral set `V = {(a, b), (b, c), (c, a)}` of equal-weight pairs of empty-pattern words admits
no subset `L_V` containing exactly one word from each pair. -/
theorem counterexample_prop_constructing_language :
    ∃ (P : VirtuallyAbelianPresentation) (S : Finset (Multiplicative ℤ))
      (πs : Fin 2 → List (Fin P.yGenList.length))
      (V : Set ((i : Fin 2) → Fin (P.patternDim (πs i)) → ℕ)),
      Submonoid.closure (S : Set (Multiplicative ℤ)) = ⊤ ∧
      Describes P (Multiplicative ℤ) (MonoidHom.id _) S (fun _ ↦ 1) ∧
      (∀ i, πs i ∈ P.allPatterns) ∧
      PolyhedralSet.IsPolyhedral
        ((fun v m ↦ (v m : ℤ)) '' (P.productPhi πs '' V)) ∧
      (∀ vs ∈ V, ∀ i j : Fin 2,
        P.weightPatternedWord (πs i) (vs i) = P.weightPatternedWord (πs j) (vs j)) ∧
      ¬ ∃ L : Set (List (NormalFormWord P.rank P.index)),
        ∀ vs ∈ V, ∃! w : List (NormalFormWord P.rank P.index),
          w ∈ L ∧ ∃ i : Fin 2, w = P.patternedWordList (πs i) (vs i) := by
  let P := intPresentation
  let πs : Fin 2 → List (Fin P.yGenList.length) := fun _ ↦ []
  let g0 : Fin P.numGens := ⟨0, Nat.zero_lt_two⟩
  let g1 : Fin P.numGens := ⟨1, Nat.one_lt_two⟩
  have hgen0_eval : intRealizes.decomp.evalNF (P.genNF g0) = Multiplicative.ofAdd (1 : ℤ) := by
    rw [P.genNF_apply, intRealizes.evalNF_evalSymbolList]
    change intSubgroupTransversal.evalSymbolList [.basisPos 0] = _
    rw [SubgroupTransversal.evalSymbolList_cons, SubgroupTransversal.evalSymbolList_nil,
      mul_one, intSubgroupTransversal_evalSymbol]; rfl
  have hgen1_eval : intRealizes.decomp.evalNF (P.genNF g1) = Multiplicative.ofAdd (-1 : ℤ) := by
    rw [P.genNF_apply, intRealizes.evalNF_evalSymbolList]
    change intSubgroupTransversal.evalSymbolList [.basisNeg 0] = _
    rw [SubgroupTransversal.evalSymbolList_cons, SubgroupTransversal.evalSymbolList_nil,
      mul_one, intSubgroupTransversal_evalSymbol]; rfl
  have hgen_mem : ∀ g : Fin P.numGens, intRealizes.decomp.evalNF (P.genNF g) ≠ 1 →
      P.genNF g ∈ P.xGenList := by
    intro g hne1
    rw [P.mem_xGenList_iff, intRealizes.mem_extGenList_iff_wordEval]
    refine ⟨⟨[⟨intRealizes.decomp.evalNF (P.genNF g), intRealizes.evalNF_genNF_mem g⟩],
      by simp, P.indexPos, by simpa [wordEval_singleton] using hne1, by simp⟩, ?_⟩
    apply Fin.ext
    have h1 := (P.genNF g).transIdx.2; have h2 := P.zeroTrans.2
    change (P.genNF g).transIdx.1 < 1 at h1; change P.zeroTrans.1 < 1 at h2; omega
  have hgen0_mem : P.genNF g0 ∈ P.xGenList := hgen_mem g0 (by
    rw [hgen0_eval]; intro h; have := congrArg Multiplicative.toAdd h; simp at this)
  have hgen1_mem : P.genNF g1 ∈ P.xGenList := hgen_mem g1 (by
    rw [hgen1_eval]; intro h; have := congrArg Multiplicative.toAdd h; simp at this)
  obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.mp hgen0_mem
  obtain ⟨i₁, hi₁⟩ := List.mem_iff_get.mp hgen1_mem
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have hnf : P.genNF g0 = P.genNF g1 := by rw [← hi₀, ← hi₁, h]
    have hev := congrArg intRealizes.decomp.evalNF hnf
    rw [hgen0_eval, hgen1_eval] at hev
    have := congrArg Multiplicative.toAdd hev; simp at this
  have hdim : P.patternDim [] = P.xGenList.length := by rw [P.patternDim_apply]; simp
  let j₀ : Fin (P.patternDim []) := ⟨i₀.1, by rw [hdim]; exact i₀.2⟩
  let j₁ : Fin (P.patternDim []) := ⟨i₁.1, by rw [hdim]; exact i₁.2⟩
  have hj01 : j₀ ≠ j₁ := fun h ↦ hi01 (Fin.ext (by simpa [j₀, j₁] using congrArg Fin.val h))
  let a : Fin (P.patternDim []) → ℕ := fun m ↦ if m = j₀ then 2 else 0
  let b : Fin (P.patternDim []) → ℕ := fun m ↦ if m = j₀ then 1 else if m = j₁ then 1 else 0
  let c : Fin (P.patternDim []) → ℕ := fun m ↦ if m = j₁ then 2 else 0
  have hab : a ≠ b := fun h ↦ by have := congrFun h j₀; simp [a, b] at this
  have hbc : b ≠ c := fun h ↦ by have := congrFun h j₀; simp [b, c, hj01] at this
  have hca : c ≠ a := fun h ↦ by have := congrFun h j₀; simp [c, a, hj01] at this
  have hwt_all : ∀ v : Fin (P.patternDim []) → ℕ, P.weightPatternedWord [] v = ∑ m, v m := by
    intro v
    rw [P.weightPatternedWord_apply, P.patternedWordList_nil, P.weightNFList_xBlockList]
    have hsum1 : ∑ i : Fin P.xGenList.length,
        P.headBlock v i * (P.extGenWeight (P.xGen i) : ℕ) =
        ∑ i : Fin P.xGenList.length, P.headBlock v i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intPresentation_extGenWeight_eq_one ((P.mem_xGenList_iff _).mp (P.xGen_mem i)).1,
        mul_one]
    rw [hsum1]
    exact Fintype.sum_equiv (finCongr hdim.symm) _ _ fun i ↦ by rw [P.headBlock_apply]; rfl
  have hwta : P.weightPatternedWord [] a = 2 := by rw [hwt_all]; simp [a]
  have hwtb : P.weightPatternedWord [] b = 2 := by
    rw [hwt_all]
    have hsplit : (fun m : Fin (P.patternDim []) ↦ b m) =
        (fun m ↦ (if m = j₀ then 1 else 0) + (if m = j₁ then 1 else 0)) := by
      funext m; dsimp only [b]; split_ifs with h1 h2
      · subst h1; exact absurd h2 hj01
      all_goals simp
    rw [hsplit, Finset.sum_add_distrib]; simp
  have hwtc : P.weightPatternedWord [] c = 2 := by rw [hwt_all]; simp [c]
  let mkPair : (Fin (P.patternDim []) → ℕ) → (Fin (P.patternDim []) → ℕ) →
      ((i : Fin 2) → Fin (P.patternDim (πs i)) → ℕ) := fun u v i ↦ if i = 0 then u else v
  let V : Set ((i : Fin 2) → Fin (P.patternDim (πs i)) → ℕ) :=
    {mkPair a b, mkPair b c, mkPair c a}
  refine ⟨P, intGenFinset, πs, V, intGenFinset_closure, (describes_iff ..).mpr ⟨intRealizes⟩,
    fun _ ↦ (P.mem_allPatterns_iff []).mpr (Nat.zero_le _), ?_, ?_, ?_⟩
  · exact PolyhedralSet.IsPolyhedral.finite
      ((((Set.finite_singleton _).union ((Set.finite_singleton _).union
        (Set.finite_singleton _))).image _).image _)
  · intro vs hvs i j
    have hwt_pair : ∀ (u v : Fin (P.patternDim []) → ℕ),
        P.weightPatternedWord [] u = 2 → P.weightPatternedWord [] v = 2 →
        ∀ k : Fin 2, P.weightPatternedWord (πs k) (mkPair u v k) = 2 := fun u v hu hv k ↦ by
      fin_cases k <;> simp [πs, mkPair, hu, hv]
    rcases hvs with rfl | rfl | rfl
    · rw [hwt_pair a b hwta hwtb i, hwt_pair a b hwta hwtb j]
    · rw [hwt_pair b c hwtb hwtc i, hwt_pair b c hwtb hwtc j]
    · rw [hwt_pair c a hwtc hwta i, hwt_pair c a hwtc hwta j]
  · rintro ⟨L, hL⟩
    have hxor : ∀ (u v : Fin (P.patternDim []) → ℕ),
        mkPair u v ∈ V → u ≠ v →
        (P.patternedWordList [] u ∈ L ↔ P.patternedWordList [] v ∉ L) := by
      intro u v huv hne
      obtain ⟨w, ⟨hwL, i, hwi⟩, huniq⟩ := hL (mkPair u v) huv
      have h0 : P.patternedWordList (πs 0) (mkPair u v 0) = P.patternedWordList [] u := rfl
      have h1 : P.patternedWordList (πs 1) (mkPair u v 1) = P.patternedWordList [] v := rfl
      constructor
      · intro huL hvL
        exact hne (P.patternedWordList_injective []
          ((huniq _ ⟨huL, 0, h0.symm⟩).trans (huniq _ ⟨hvL, 1, h1.symm⟩).symm))
      · intro hvNotL
        fin_cases i
        · change w = P.patternedWordList [] u at hwi; exact hwi ▸ hwL
        · change w = P.patternedWordList [] v at hwi; exact absurd (hwi ▸ hwL) hvNotL
    have h1 := hxor a b (by simp [V]) hab
    have h2 := hxor b c (by simp [V]) hbc
    have h3 := hxor c a (by simp [V]) hca
    tauto

end CounterexampleProp310

/-! ### Part 1 (continued): Repaired Constructive Proposition 3.19 -/

namespace VirtuallyAbelianPresentation

variable (P : VirtuallyAbelianPresentation)

/-- Projection matrix selecting the `i`-th pattern block from `ℤ^{m_{\bm{π}}}` to `ℤ^{m_{π_i}}`. -/
def blockProjMatrix {d : ℕ} (πs : Fin d → List (Fin P.yGenList.length)) (i : Fin d) :
    Matrix (Fin (P.patternDim (πs i))) (Fin (P.productPatternDim πs)) ℤ :=
  Matrix.of fun r m ↦
    if m = finSigmaFinEquiv (n := fun k ↦ P.patternDim (πs k)) ⟨i, r⟩ then 1 else 0

/-- Applying `blockProjMatrix πs i` extracts the `i`-th block coordinates of `u`. -/
@[simp, grind =]
theorem blockProjMatrix_mulVec {d : ℕ} (πs : Fin d → List (Fin P.yGenList.length))
    (i : Fin d) (u : Fin (P.productPatternDim πs) → ℤ) (r : Fin (P.patternDim (πs i))) :
    (P.blockProjMatrix πs i).mulVec u r =
      u (finSigmaFinEquiv (n := fun k ↦ P.patternDim (πs k)) ⟨i, r⟩) := by
  simp [blockProjMatrix, Matrix.mulVec, dotProduct]

/-- Applying `blockProjMatrix πs i` to the product embedding of `vs` recovers `vs i`. -/
theorem blockProjMatrix_mulVec_productPhi {d : ℕ} (πs : Fin d → List (Fin P.yGenList.length))
    (i : Fin d) (vs : (k : Fin d) → Fin (P.patternDim (πs k)) → ℕ) :
    (P.blockProjMatrix πs i).mulVec (fun m ↦ (P.productPhi πs vs m : ℤ)) =
      fun r ↦ (vs i r : ℤ) := by
  funext r; rw [P.blockProjMatrix_mulVec, P.productPhi_apply_finSigmaFinEquiv]

/-- Weight vector of block `i` embedded into `ℤ^{m_{\bm{π}}}`. -/
def blockWeightVec {d : ℕ} (πs : Fin d → List (Fin P.yGenList.length)) (i : Fin d) :
    Fin (P.productPatternDim πs) → ℤ :=
  fun m ↦
    let p := (finSigmaFinEquiv (n := fun k ↦ P.patternDim (πs k))).symm m
    if p.1 = i then (P.weightVecA (πs p.1) p.2 : ℤ) else 0

/-- Dot product of `blockWeightVec πs i` with `u` computes the linear weight part of block `i`. -/
theorem sum_blockWeightVec_mul {d : ℕ} (πs : Fin d → List (Fin P.yGenList.length))
    (i : Fin d) (u : Fin (P.productPatternDim πs) → ℤ) :
    ∑ m : Fin (P.productPatternDim πs), P.blockWeightVec πs i m * u m =
      ∑ r : Fin (P.patternDim (πs i)),
        (P.weightVecA (πs i) r : ℤ) *
          u (finSigmaFinEquiv (n := fun k ↦ P.patternDim (πs k)) ⟨i, r⟩) := by
  rw [← (finSigmaFinEquiv (n := fun k ↦ P.patternDim (πs k))).sum_comp, Fintype.sum_sigma,
    Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hbw : P.blockWeightVec πs i
        (finSigmaFinEquiv (n := fun k ↦ P.patternDim (πs k)) ⟨i, r⟩) =
        (P.weightVecA (πs i) r : ℤ) := by
      dsimp only [blockWeightVec]
      rw [Equiv.symm_apply_apply]
      simp
    rw [hbw]
  · intro k _ hki
    exact Finset.sum_eq_zero fun r _ ↦ by simp [blockWeightVec, hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Affine weight identity on `productPhi πs vs` using `blockWeightVec`. -/
theorem weightPatternedWord_cast_eq_blockWeightVec {d : ℕ}
    (πs : Fin d → List (Fin P.yGenList.length)) (i : Fin d)
    (vs : (k : Fin d) → Fin (P.patternDim (πs k)) → ℕ) :
    (P.weightPatternedWord (πs i) (vs i) : ℤ) =
      (P.weightConstB (πs i) : ℤ) +
        ∑ m : Fin (P.productPatternDim πs),
          P.blockWeightVec πs i m * (P.productPhi πs vs m : ℤ) := by
  rw [P.sum_blockWeightVec_mul, P.weightPatternedWord_eq]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [P.productPhi_apply_finSigmaFinEquiv, mul_comm]

/-- Computable polyhedral description of the slice of `D_V ∩ ℕ^{m_{\bm{π}}}` where coordinate `i`
is the first index realizing the minimum patterned-word weight. -/
def minWeightSliceDesc {d : ℕ} (πs : Fin d → List (Fin P.yGenList.length))
    (D_V : PolyhedralSet.Desc (P.productPatternDim πs)) (i : Fin d) :
    PolyhedralSet.Desc (P.productPatternDim πs) :=
  let ltConstraints := ((List.finRange d).filter fun j ↦ j < i).map fun j ↦
    PolyhedralSet.Desc.lt (P.blockWeightVec πs i - P.blockWeightVec πs j)
      ((P.weightConstB (πs j) : ℤ) - (P.weightConstB (πs i) : ℤ))
  let leConstraints := ((List.finRange d).filter fun j ↦ i < j).map fun j ↦
    PolyhedralSet.Desc.le (P.blockWeightVec πs i - P.blockWeightVec πs j)
      ((P.weightConstB (πs j) : ℤ) - (P.weightConstB (πs i) : ℤ))
  ((D_V.inter (PolyhedralSet.Desc.natOrthant (P.productPatternDim πs))).inter
    (PolyhedralSet.Desc.listInter ltConstraints)).inter
    (PolyhedralSet.Desc.listInter leConstraints)

/-- Exact characterization of `(P.minWeightSliceDesc πs D_V i).toSet`. -/
theorem mem_minWeightSliceDesc_iff {d : ℕ} (πs : Fin d → List (Fin P.yGenList.length))
    (D_V : PolyhedralSet.Desc (P.productPatternDim πs)) (i : Fin d)
    (u : Fin (P.productPatternDim πs) → ℤ) :
    u ∈ (P.minWeightSliceDesc πs D_V i).toSet ↔
      ∃ vs : (k : Fin d) → Fin (P.patternDim (πs k)) → ℕ,
        u = (fun m ↦ (P.productPhi πs vs m : ℤ)) ∧
        (fun m ↦ (P.productPhi πs vs m : ℤ)) ∈ D_V.toSet ∧
        (∀ j : Fin d, j < i →
          P.weightPatternedWord (πs i) (vs i) < P.weightPatternedWord (πs j) (vs j)) ∧
        (∀ j : Fin d, i < j →
          P.weightPatternedWord (πs i) (vs i) ≤ P.weightPatternedWord (πs j) (vs j)) := by
  simp only [minWeightSliceDesc, PolyhedralSet.Desc.toSet_inter,
    PolyhedralSet.Desc.toSet_natOrthant, PolyhedralSet.Desc.toSet_listInter,
    Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  have hdiff : ∀ (vs : (k : Fin d) → Fin (P.patternDim (πs k)) → ℕ) (j : Fin d),
      ∑ m : Fin (P.productPatternDim πs),
        (P.blockWeightVec πs i - P.blockWeightVec πs j) m * (P.productPhi πs vs m : ℤ) =
        ((P.weightPatternedWord (πs i) (vs i) : ℤ) - (P.weightConstB (πs i) : ℤ)) -
        ((P.weightPatternedWord (πs j) (vs j) : ℤ) - (P.weightConstB (πs j) : ℤ)) := by
    intro vs j
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hi := P.weightPatternedWord_cast_eq_blockWeightVec πs i vs
    have hj := P.weightPatternedWord_cast_eq_blockWeightVec πs j vs
    linarith
  constructor
  · rintro ⟨⟨⟨huD, hu0⟩, hlt⟩, hle⟩
    let vNat : Fin (P.productPatternDim πs) → ℕ := fun m ↦ (u m).toNat
    let vs := (P.productPhi πs).symm vNat
    have huv : u = fun m ↦ (P.productPhi πs vs m : ℤ) := funext fun m ↦ by
      rw [congrFun ((P.productPhi πs).apply_symm_apply vNat) m]
      exact (Int.toNat_of_nonneg (hu0 m)).symm
    refine ⟨vs, huv, huv ▸ huD, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have h := hlt _ ⟨j, hj, rfl⟩
      simp only [PolyhedralSet.Desc.toSet_lt, Set.mem_ofPred_eq] at h
      rw [huv, hdiff vs j] at h; omega
    · have h := hle _ ⟨j, hj, rfl⟩
      simp only [PolyhedralSet.Desc.toSet_le, Set.mem_ofPred_eq] at h
      rw [huv, hdiff vs j] at h; omega
  · rintro ⟨vs, rfl, hD, hlt, hle⟩
    refine ⟨⟨⟨hD, fun m ↦ Int.natCast_nonneg _⟩, ?_⟩, ?_⟩
    · rintro _ ⟨j, hj, rfl⟩
      simp only [PolyhedralSet.Desc.toSet_lt, Set.mem_ofPred_eq, hdiff vs j]
      have := hlt j hj; omega
    · rintro _ ⟨j, hj, rfl⟩
      simp only [PolyhedralSet.Desc.toSet_le, Set.mem_ofPred_eq, hdiff vs j]
      have := hle j hj; omega

/-- Projection of the `i`-th minimal-weight slice onto the `i`-th pattern block. -/
def minWeightProjDesc {d : ℕ} (πs : Fin d → List (Fin P.yGenList.length))
    (D_V : PolyhedralSet.Desc (P.productPatternDim πs)) (i : Fin d) :
    PolyhedralSet.Desc (P.patternDim (πs i)) :=
  (P.minWeightSliceDesc πs D_V i).image (P.blockProjMatrix πs i) 0

/-- Exact characterization of natural vectors belonging to `minWeightProjDesc`. -/
theorem mem_minWeightProjDesc_iff {d : ℕ} (πs : Fin d → List (Fin P.yGenList.length))
    (D_V : PolyhedralSet.Desc (P.productPatternDim πs)) (i : Fin d)
    (w : Fin (P.patternDim (πs i)) → ℕ) :
    (fun r ↦ (w r : ℤ)) ∈ (P.minWeightProjDesc πs D_V i).toSet ↔
      ∃ vs : (k : Fin d) → Fin (P.patternDim (πs k)) → ℕ,
        (fun m ↦ (P.productPhi πs vs m : ℤ)) ∈ D_V.toSet ∧
        (∀ j : Fin d, j < i →
          P.weightPatternedWord (πs i) (vs i) < P.weightPatternedWord (πs j) (vs j)) ∧
        (∀ j : Fin d, i < j →
          P.weightPatternedWord (πs i) (vs i) ≤ P.weightPatternedWord (πs j) (vs j)) ∧
        vs i = w := by
  simp only [minWeightProjDesc, PolyhedralSet.Desc.toSet_image, Set.mem_image, add_zero,
    P.mem_minWeightSliceDesc_iff]
  constructor
  · rintro ⟨u, ⟨vs, rfl, hD, hlt, hle⟩, hproj⟩
    rw [P.blockProjMatrix_mulVec_productPhi] at hproj
    refine ⟨vs, hD, hlt, hle, funext fun r ↦ Int.ofNat.inj (congrFun hproj r)⟩
  · rintro ⟨vs, hD, hlt, hle, hwi⟩
    refine ⟨fun m ↦ (P.productPhi πs vs m : ℤ), ⟨vs, rfl, hD, hlt, hle⟩, ?_⟩
    rw [P.blockProjMatrix_mulVec_productPhi, hwi]

/-- Selection language `L_V` of minimal-weight patterned words built from `D_V`. -/
def constructingLanguageSet {d : ℕ} (πs : Fin d → List (Fin P.yGenList.length))
    (D_V : PolyhedralSet.Desc (P.productPatternDim πs)) :
    Set (List (NormalFormWord P.rank P.index)) :=
  ⋃ i : Fin d, (fun w ↦ P.patternedWordList (πs i) w) ''
    {w : Fin (P.patternDim (πs i)) → ℕ |
      (fun r ↦ (w r : ℤ)) ∈ (P.minWeightProjDesc πs D_V i).toSet}

/-- Explicit `ℕ`-rational expression for the ball growth series of `constructingLanguageSet`. -/
def constructingLanguageNRational {d : ℕ} (πs : Fin d → List (Fin P.yGenList.length))
    (D_V : PolyhedralSet.Desc (P.productPatternDim πs)) : PowerSeries.NRationalExpr :=
  PowerSeries.NRationalExpr.listSum
    ((List.finRange d).map fun i ↦
      (P.minWeightProjDesc πs D_V i).weightedBallNRational
        (P.weightVecA (πs i)) (P.weightConstB (πs i)))

/-- `constructingLanguageNRational` is always well-formed. -/
theorem wellFormed_constructingLanguageNRational {d : ℕ}
    (πs : Fin d → List (Fin P.yGenList.length))
    (D_V : PolyhedralSet.Desc (P.productPatternDim πs)) :
    (P.constructingLanguageNRational πs D_V).WellFormed := by
  refine PowerSeries.NRationalExpr.wellFormed_listSum ?_
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  exact PolyhedralSet.Desc.wellFormed_weightedBallNRational _ _ _

/-- Minimum patterned-word weight across the `d` components of a tuple `vs`. -/
def tupleMinWeight {d : ℕ} (hd : 0 < d) (πs : Fin d → List (Fin P.yGenList.length))
    (vs : (i : Fin d) → Fin (P.patternDim (πs i)) → ℕ) : ℕ :=
  Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun j ↦ P.weightPatternedWord (πs j) (vs j)

/-- Unfolding identity for `tupleMinWeight`. -/
theorem tupleMinWeight_apply {d : ℕ} (hd : 0 < d) (πs : Fin d → List (Fin P.yGenList.length))
    (vs : (i : Fin d) → Fin (P.patternDim (πs i)) → ℕ) :
    P.tupleMinWeight hd πs vs =
      Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        fun j ↦ P.weightPatternedWord (πs j) (vs j) := by
  rfl

/-- Every nonempty tuple has a unique first index minimizing patterned-word weight. -/
private theorem existsUnique_minWeightIdx {d : ℕ} (hd : 0 < d)
    (πs : Fin d → List (Fin P.yGenList.length))
    (vs : (k : Fin d) → Fin (P.patternDim (πs k)) → ℕ) :
    ∃! i : Fin d,
      (∀ j : Fin d, j < i →
        P.weightPatternedWord (πs i) (vs i) < P.weightPatternedWord (πs j) (vs j)) ∧
      (∀ j : Fin d, i < j →
        P.weightPatternedWord (πs i) (vs i) ≤ P.weightPatternedWord (πs j) (vs j)) := by
  classical
  let m := P.tupleMinWeight hd πs vs
  have hmin_le : ∀ j : Fin d, m ≤ P.weightPatternedWord (πs j) (vs j) := fun j ↦
    Finset.inf'_le (f := fun k ↦ P.weightPatternedWord (πs k) (vs k)) (Finset.mem_univ j)
  let mins : Finset (Fin d) :=
    Finset.univ.filter fun j ↦ P.weightPatternedWord (πs j) (vs j) = m
  have hne : mins.Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      (fun k ↦ P.weightPatternedWord (πs k) (vs k))
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm⟩⟩
  let i₀ := mins.min' hne
  have hi₀_eq : P.weightPatternedWord (πs i₀) (vs i₀) = m :=
    (Finset.mem_filter.mp (Finset.min'_mem mins hne)).2
  refine ⟨i₀, ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    have hle := hmin_le j
    have hne_m : P.weightPatternedWord (πs j) (vs j) ≠ m := by
      intro heq
      have hj_mem : j ∈ mins := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      exact not_le_of_gt hj (Finset.min'_le mins j hj_mem)
    omega
  · intro j _
    rw [hi₀_eq]; exact hmin_le j
  · rintro i ⟨hlt, hle⟩
    rcases lt_trichotomy i i₀ with h1 | rfl | h2
    · have hi_le : P.weightPatternedWord (πs i) (vs i) ≤
          P.weightPatternedWord (πs i₀) (vs i₀) := hle i₀ h1
      have hi_m : P.weightPatternedWord (πs i) (vs i) = m :=
        le_antisymm (hi_le.trans hi₀_eq.le) (hmin_le i)
      exact absurd h1 (not_lt_of_ge (Finset.min'_le mins i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_m⟩)))
    · rfl
    · have := hlt i₀ h2
      have := hmin_le i
      omega

/-- Exact minimal-weight representative property of `constructingLanguageSet` under pairwise
disjointness across distinct tuples. -/
theorem existsUnique_mem_constructingLanguageSet {d : ℕ} (hd : 0 < d)
    (πs : Fin d → List (Fin P.yGenList.length))
    (D_V : PolyhedralSet.Desc (P.productPatternDim πs))
    (hdisj : ∀ vs₁, (fun m ↦ (P.productPhi πs vs₁ m : ℤ)) ∈ D_V.toSet →
      ∀ vs₂, (fun m ↦ (P.productPhi πs vs₂ m : ℤ)) ∈ D_V.toSet →
      vs₁ ≠ vs₂ → ∀ i j : Fin d,
        P.patternedWordList (πs i) (vs₁ i) ≠ P.patternedWordList (πs j) (vs₂ j))
    {vs : (k : Fin d) → Fin (P.patternDim (πs k)) → ℕ}
    (hvs : (fun m ↦ (P.productPhi πs vs m : ℤ)) ∈ D_V.toSet) :
    (∃! w : List (NormalFormWord P.rank P.index),
      w ∈ P.constructingLanguageSet πs D_V ∧
      ∃ i : Fin d, w = P.patternedWordList (πs i) (vs i)) ∧
    ∀ w ∈ P.constructingLanguageSet πs D_V,
      (∃ i : Fin d, w = P.patternedWordList (πs i) (vs i)) →
      ∀ j : Fin d, P.weightNFList w ≤ P.weightPatternedWord (πs j) (vs j) := by
  obtain ⟨i₀, ⟨hlt₀, hle₀⟩, huniq₀⟩ := P.existsUnique_minWeightIdx hd πs vs
  have hmem₀ : P.patternedWordList (πs i₀) (vs i₀) ∈ P.constructingLanguageSet πs D_V := by
    rw [constructingLanguageSet, Set.mem_iUnion]
    exact ⟨i₀, vs i₀, (P.mem_minWeightProjDesc_iff πs D_V i₀ (vs i₀)).mpr
      ⟨vs, hvs, hlt₀, hle₀, rfl⟩, rfl⟩
  have huniqW : ∀ w, w ∈ P.constructingLanguageSet πs D_V →
      (∃ i : Fin d, w = P.patternedWordList (πs i) (vs i)) →
      w = P.patternedWordList (πs i₀) (vs i₀) := by
    intro w hw ⟨j, hwj⟩
    rw [constructingLanguageSet, Set.mem_iUnion] at hw
    obtain ⟨i, u, hu, hwu⟩ := hw
    obtain ⟨vs', hvs', hlt', hle', rfl⟩ := (P.mem_minWeightProjDesc_iff πs D_V i u).mp hu
    have hvs_eq : vs' = vs := by
      by_contra hne
      exact hdisj vs' hvs' vs hvs hne i j (hwu.trans hwj)
    subst hvs_eq
    have hi_eq : i = i₀ := huniq₀ i ⟨hlt', hle'⟩
    subst hi_eq
    exact hwu.symm
  refine ⟨⟨P.patternedWordList (πs i₀) (vs i₀), ⟨hmem₀, i₀, rfl⟩,
    fun w ⟨hwL, hwex⟩ ↦ huniqW w hwL hwex⟩, ?_⟩
  intro w hwL hwex j
  rw [huniqW w hwL hwex, ← P.weightPatternedWord_apply]
  rcases lt_trichotomy j i₀ with h1 | rfl | h2
  · exact (hlt₀ j h1).le
  · exact le_rfl
  · exact hle₀ j h2

private theorem finite_weighted_nat_ball {m : ℕ} (w : Fin m → ℕ+) (B r : ℕ) :
    {v : Fin m → ℕ | B + ∑ k : Fin m, v k * (w k : ℕ) ≤ r}.Finite := by
  have hbound : ∀ v ∈ {v : Fin m → ℕ | B + ∑ k : Fin m, v k * (w k : ℕ) ≤ r},
      ∀ k : Fin m, v k < r + 1 := by
    intro v hv k
    have hv' : B + ∑ j : Fin m, v j * (w j : ℕ) ≤ r := hv
    have hterm : v k ≤ ∑ j : Fin m, v j * (w j : ℕ) :=
      (Nat.le_mul_of_pos_right (v k) (w k).pos).trans
        (Finset.single_le_sum (f := fun j ↦ v j * (w j : ℕ))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
    omega
  have : Finite {v : Fin m → ℕ | B + ∑ k : Fin m, v k * (w k : ℕ) ≤ r} :=
    Finite.of_injective (fun v k ↦ (⟨v.1 k, hbound v.1 v.2 k⟩ : Fin (r + 1))) fun u v huv ↦ by
      ext k; exact congrArg Fin.val (congrFun huv k)
  exact Set.toFinite _

/-- Under pairwise disjointness across distinct tuples, the `ℕ`-rational expression
`constructingLanguageNRational` evaluates to the weighted ball growth series of
`constructingLanguageSet`. -/
theorem eval_constructingLanguageNRational_eq_languageBallSeries {d : ℕ}
    (πs : Fin d → List (Fin P.yGenList.length))
    (D_V : PolyhedralSet.Desc (P.productPatternDim πs))
    (hdisj : ∀ vs₁, (fun m ↦ (P.productPhi πs vs₁ m : ℤ)) ∈ D_V.toSet →
      ∀ vs₂, (fun m ↦ (P.productPhi πs vs₂ m : ℤ)) ∈ D_V.toSet →
      vs₁ ≠ vs₂ → ∀ i j : Fin d,
        P.patternedWordList (πs i) (vs₁ i) ≠ P.patternedWordList (πs j) (vs₂ j)) :
    (P.constructingLanguageNRational πs D_V).eval =
      PowerSeries.mk fun r ↦
        (Set.ncard {w ∈ P.constructingLanguageSet πs D_V | P.weightNFList w ≤ r} : ℤ) := by
  let L : Fin d → Set (List (NormalFormWord P.rank P.index)) := fun i ↦
    (fun w ↦ P.patternedWordList (πs i) w) ''
      {w : Fin (P.patternDim (πs i)) → ℕ |
        (fun k ↦ (w k : ℤ)) ∈ (P.minWeightProjDesc πs D_V i).toSet}
  have hpair : Pairwise (fun i₁ i₂ : Fin d ↦ Disjoint (L i₁) (L i₂)) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    rintro w ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
    obtain ⟨vs₁, hD₁, hlt₁, hle₁, rfl⟩ := (P.mem_minWeightProjDesc_iff πs D_V i₁ u₁).mp hu₁
    obtain ⟨vs₂, hD₂, hlt₂, hle₂, rfl⟩ := (P.mem_minWeightProjDesc_iff πs D_V i₂ u₂).mp hu₂
    have hvs_eq : vs₁ = vs₂ := by
      by_contra hvs_ne
      exact hdisj vs₁ hD₁ vs₂ hD₂ hvs_ne i₁ i₂ hEq.symm
    subst hvs_eq
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have := hle₁ i₂ h12; have := hlt₂ i₁ h12; omega
    · have := hlt₁ i₂ h21; have := hle₂ i₁ h21; omega
  have hslice_card : ∀ (i : Fin d) (r : ℕ),
      Set.ncard {w ∈ L i | P.weightNFList w ≤ r} =
        Set.ncard {v : Fin (P.patternDim (πs i)) → ℕ |
          (fun k ↦ (v k : ℤ)) ∈ (P.minWeightProjDesc πs D_V i).toSet ∧
          P.weightConstB (πs i) + ∑ k : Fin (P.patternDim (πs i)),
            v k * (P.weightVecA (πs i) k : ℕ) ≤ r} := by
    intro i r
    refine (Set.ncard_congr (fun v _ ↦ P.patternedWordList (πs i) v) ?_ ?_ ?_).symm
    · intro v hv
      refine ⟨⟨v, hv.1, rfl⟩, ?_⟩
      rw [← P.weightPatternedWord_apply, P.weightPatternedWord_eq]
      exact hv.2
    · intro v₁ v₂ _ _ h; exact P.patternedWordList_injective (πs i) h
    · rintro w ⟨⟨v, hv, rfl⟩, hr⟩
      refine ⟨v, ⟨hv, ?_⟩, rfl⟩
      rwa [← P.weightPatternedWord_apply, P.weightPatternedWord_eq] at hr
  have hslice_fin : ∀ (i : Fin d) (r : ℕ), {w ∈ L i | P.weightNFList w ≤ r}.Finite := by
    intro i r
    have hfinV : {v : Fin (P.patternDim (πs i)) → ℕ |
        (fun k ↦ (v k : ℤ)) ∈ (P.minWeightProjDesc πs D_V i).toSet ∧
        P.weightConstB (πs i) + ∑ k : Fin (P.patternDim (πs i)),
          v k * (P.weightVecA (πs i) k : ℕ) ≤ r}.Finite :=
      (finite_weighted_nat_ball (P.weightVecA (πs i)) (P.weightConstB (πs i)) r).subset
        fun _ hv ↦ hv.2
    refine (hfinV.image (P.patternedWordList (πs i))).subset ?_
    rintro w ⟨⟨v, hv, rfl⟩, hr⟩
    refine ⟨v, ⟨hv, ?_⟩, rfl⟩
    rwa [← P.weightPatternedWord_apply, P.weightPatternedWord_eq] at hr
  ext r
  rw [constructingLanguageNRational, PowerSeries.NRationalExpr.eval_listSum, List.map_map,
    PowerSeries.coeff_mk]
  have hsum_list : ∀ l : List (Fin d),
      PowerSeries.coeff r
        ((l.map ((PowerSeries.NRationalExpr.eval) ∘ fun i ↦
          (P.minWeightProjDesc πs D_V i).weightedBallNRational
            (P.weightVecA (πs i)) (P.weightConstB (πs i)))).sum) =
      (l.map fun i ↦ (Set.ncard {w ∈ L i | P.weightNFList w ≤ r} : ℤ)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.sum_cons, map_add, ih, List.map_cons, List.sum_cons]
      congr 1
      rw [Function.comp_apply, PolyhedralSet.Desc.eval_weightedBallNRational,
        PolyhedralSet.weightedBallSeries_def, PowerSeries.coeff_mk, hslice_card i r]
  rw [hsum_list (List.finRange d)]
  have hsum_fin :
      ((List.finRange d).map fun i ↦ (Set.ncard {w ∈ L i | P.weightNFList w ≤ r} : ℤ)).sum =
        ∑ i : Fin d, (Set.ncard {w ∈ L i | P.weightNFList w ≤ r} : ℤ) := by
    rw [Finset.sum_eq_multiset_sum]
    simp [Finset.univ, Fintype.elems, List.finRange]
  rw [hsum_fin, ← Nat.cast_sum]
  congr 1
  have hball_eq : {w ∈ P.constructingLanguageSet πs D_V | P.weightNFList w ≤ r} =
      ⋃ i ∈ (Finset.univ : Finset (Fin d)), {w ∈ L i | P.weightNFList w ≤ r} := by
    ext w
    simp [constructingLanguageSet, L]
  rw [hball_eq]
  have hdisj_ball : (Set.univ : Set (Fin d)).PairwiseDisjoint
      fun i ↦ {w ∈ L i | P.weightNFList w ≤ r} := by
    intro i₁ _ i₂ _ hne
    exact (hpair hne).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  have hbiUnion : ∀ s : Finset (Fin d),
      Set.ncard (⋃ i ∈ s, {w ∈ L i | P.weightNFList w ≤ r}) =
        ∑ i ∈ s, Set.ncard {w ∈ L i | P.weightNFList w ≤ r} := by
    intro s
    classical
    refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
    have hdisj_ab : Disjoint {w ∈ L a | P.weightNFList w ≤ r}
        (⋃ i ∈ s, {w ∈ L i | P.weightNFList w ≤ r}) := by
      rw [Set.disjoint_iUnion_right]; intro b
      rw [Set.disjoint_iUnion_right]; intro hb
      exact hdisj_ball (Set.mem_univ a) (Set.mem_univ b) (fun h ↦ ha (h ▸ hb))
    have hfin_s : (⋃ i ∈ s, {w ∈ L i | P.weightNFList w ≤ r}).Finite :=
      s.finite_toSet.biUnion fun b _ ↦ hslice_fin b r
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      Set.ncard_union_eq hdisj_ab (hslice_fin a r) hfin_s, ih]
  exact (hbiUnion Finset.univ).symm

/-- Under pairwise disjointness across distinct tuples, `constructingLanguageNRational` evaluates to
the ball growth series of the tuple set `V` under `tupleMinWeight`. -/
theorem eval_constructingLanguageNRational_eq_tupleBallSeries {d : ℕ} (hd : 0 < d)
    (πs : Fin d → List (Fin P.yGenList.length))
    (D_V : PolyhedralSet.Desc (P.productPatternDim πs))
    (hdisj : ∀ vs₁, (fun m ↦ (P.productPhi πs vs₁ m : ℤ)) ∈ D_V.toSet →
      ∀ vs₂, (fun m ↦ (P.productPhi πs vs₂ m : ℤ)) ∈ D_V.toSet →
      vs₁ ≠ vs₂ → ∀ i j : Fin d,
        P.patternedWordList (πs i) (vs₁ i) ≠ P.patternedWordList (πs j) (vs₂ j)) :
    (P.constructingLanguageNRational πs D_V).eval =
      PowerSeries.mk fun r ↦
        (Set.ncard {vs : (k : Fin d) → Fin (P.patternDim (πs k)) → ℕ |
          (fun m ↦ (P.productPhi πs vs m : ℤ)) ∈ D_V.toSet ∧
          P.tupleMinWeight hd πs vs ≤ r} : ℤ) := by
  rw [P.eval_constructingLanguageNRational_eq_languageBallSeries πs D_V hdisj]
  ext r
  simp only [PowerSeries.coeff_mk]
  congr 1
  let selIdx : ((k : Fin d) → Fin (P.patternDim (πs k)) → ℕ) → Fin d :=
    fun vs ↦ (P.existsUnique_minWeightIdx hd πs vs).choose
  let selWord : ((k : Fin d) → Fin (P.patternDim (πs k)) → ℕ) →
      List (NormalFormWord P.rank P.index) :=
    fun vs ↦ P.patternedWordList (πs (selIdx vs)) (vs (selIdx vs))
  have hsel_wt : ∀ vs, P.weightNFList (selWord vs) = P.tupleMinWeight hd πs vs := by
    intro vs
    obtain ⟨hlt, hle⟩ := (P.existsUnique_minWeightIdx hd πs vs).choose_spec.1
    rw [show P.weightNFList (selWord vs) =
        P.weightPatternedWord (πs (selIdx vs)) (vs (selIdx vs)) from
        (P.weightPatternedWord_apply ..).symm,
      P.tupleMinWeight_apply]
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun j _ ↦ ?_
      rcases lt_trichotomy j (selIdx vs) with h1 | rfl | h2
      · exact (hlt j h1).le
      · exact le_rfl
      · exact hle j h2
    · exact Finset.inf'_le (f := fun j ↦ P.weightPatternedWord (πs j) (vs j))
        (Finset.mem_univ (selIdx vs))
  refine (Set.ncard_congr (fun vs _ ↦ selWord vs) ?_ ?_ ?_).symm
  · intro vs hvs
    obtain ⟨hlt, hle⟩ := (P.existsUnique_minWeightIdx hd πs vs).choose_spec.1
    refine ⟨?_, by rw [hsel_wt vs]; exact hvs.2⟩
    rw [constructingLanguageSet, Set.mem_iUnion]
    exact ⟨selIdx vs, vs (selIdx vs),
      (P.mem_minWeightProjDesc_iff πs D_V (selIdx vs) (vs (selIdx vs))).mpr
        ⟨vs, hvs.1, hlt, hle, rfl⟩, rfl⟩
  · intro vs₁ vs₂ h₁ h₂ heq
    by_contra hne
    exact hdisj vs₁ h₁.1 vs₂ h₂.1 hne (selIdx vs₁) (selIdx vs₂) heq
  · rintro w ⟨hwL, hwr⟩
    rw [constructingLanguageSet, Set.mem_iUnion] at hwL
    obtain ⟨i, u, hu, rfl⟩ := hwL
    obtain ⟨vs, hD, hlt, hle, rfl⟩ := (P.mem_minWeightProjDesc_iff πs D_V i u).mp hu
    have hi_eq : i = selIdx vs :=
      (P.existsUnique_minWeightIdx hd πs vs).choose_spec.2 i ⟨hlt, hle⟩
    have hsel_eq : selWord vs = P.patternedWordList (πs i) (vs i) := by
      dsimp only [selWord]; rw [← hi_eq]
    refine ⟨vs, ⟨hD, ?_⟩, hsel_eq⟩
    rw [← hsel_wt vs, hsel_eq]
    exact hwr

end VirtuallyAbelianPresentation

/-! ### Part 2: Section 4 — Generators of `H(t)`, Permissible Tuples, and `C(π)` -/

namespace VirtuallyAbelianPresentation

variable (P : VirtuallyAbelianPresentation)

/-- Computable `n × n` integer matrix `I - T_t Φ` representing `Id_{ℤ^n} - τ_t ∘ φ|_{ℤ^n}`. -/
def twistedSubgroupMatrix (t : Fin P.index) : Matrix (Fin P.rank) (Fin P.rank) ℤ :=
  1 - P.conjMatrix t * P.endoMatrix

/-- Unfolding identity for `twistedSubgroupMatrix`. -/
theorem twistedSubgroupMatrix_apply (t : Fin P.index) :
    P.twistedSubgroupMatrix t = 1 - P.conjMatrix t * P.endoMatrix := by rfl

/-- Computable generating family for `H(t)` consisting of the columns of
`twistedSubgroupMatrix t`. -/
def twistedSubgroupGens (t : Fin P.index) : Fin P.rank → Fin P.rank → ℤ :=
  fun l i ↦ P.twistedSubgroupMatrix t i l

/-- Entry formula for `twistedSubgroupGens`. -/
@[simp, grind =]
theorem twistedSubgroupGens_apply (t : Fin P.index) (l i : Fin P.rank) :
    P.twistedSubgroupGens t l i = P.twistedSubgroupMatrix t i l := by rfl

/-- Computable normal form of `t_j * t_t * φ(t_j)⁻¹`. -/
def twistedConjTransNF (j t : Fin P.index) : NormalFormWord P.rank P.index :=
  P.mulNormalForm (P.transMul j t) (P.invNormalForm (P.endoTrans j))

/-- Unfolding identity for `twistedConjTransNF`. -/
theorem twistedConjTransNF_apply (j t : Fin P.index) :
    P.twistedConjTransNF j t =
      P.mulNormalForm (P.transMul j t) (P.invNormalForm (P.endoTrans j)) := by rfl

end VirtuallyAbelianPresentation

namespace Realizes

variable {P : VirtuallyAbelianPresentation} {G : Type*} [Group G]
  {φ : G →* G} {S : Finset G} {ω : S → ℕ+}

/-- Evaluating `twistedSubgroupMatrix t *ᵥ v` in `ℤ^n` computes `x * (t * φ(x) * t⁻¹)⁻¹`. -/
theorem evalCoords_twistedSubgroupMatrix (R : Realizes P G φ S ω) (t : Fin P.index)
    (v : Fin P.rank → ℤ) :
    R.decomp.evalCoords ((P.twistedSubgroupMatrix t).mulVec v) =
      R.decomp.evalCoords v *
        (R.decomp.trans t * φ (R.decomp.evalCoords v) * (R.decomp.trans t)⁻¹)⁻¹ := by
  have hmv : (P.twistedSubgroupMatrix t).mulVec v =
      v + -((P.conjMatrix t).mulVec (P.endoMatrix.mulVec v)) := by
    rw [P.twistedSubgroupMatrix_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      sub_eq_add_neg]
  rw [hmv, R.decomp.evalCoords_add, R.decomp.evalCoords_neg, R.evalCoords_conjMatrix,
    R.evalCoords_endoMatrix]

/-- `P.twistedSubgroupGens t` generates the twisted subgroup `H(t)` in `G`. -/
theorem subgroupOfGens_twistedSubgroupGens (R : Realizes P G φ S ω) (t : Fin P.index) :
    R.subgroupOfGens (P.twistedSubgroupGens t) =
      twistedSubgroup R.decomp.subgroup R.decomp.normal R.decomp.fullyCharacteristic φ
        (R.decomp.trans t) := by
  ext g
  rw [mem_twistedSubgroup_iff]
  constructor
  · intro hg
    obtain ⟨z, rfl⟩ := R.decomp.exists_evalCoords_eq (R.subgroupOfGens_le _ hg)
    obtain ⟨lam, hlam⟩ := (R.evalCoords_mem_subgroupOfGens_iff _ z).mp hg
    have hz : z = (P.twistedSubgroupMatrix t).mulVec lam := by
      funext i
      rw [hlam i, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    refine ⟨R.decomp.evalCoords lam, R.decomp.evalCoords_mem lam, ?_⟩
    rw [hz, R.evalCoords_twistedSubgroupMatrix]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨lam, rfl⟩ := R.decomp.exists_evalCoords_eq hx
    rw [← R.evalCoords_twistedSubgroupMatrix t lam, R.evalCoords_mem_subgroupOfGens_iff]
    refine ⟨lam, fun i ↦ ?_⟩
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- `P.twistedSubgroupGens (P.patternTrans π)` generates `H(\overline{π})`. -/
theorem subgroupOfGens_twistedSubgroupGens_patternTrans (R : Realizes P G φ S ω)
    (π : List (Fin P.yGenList.length)) :
    R.subgroupOfGens (P.twistedSubgroupGens (P.patternTrans π)) =
      twistedSubgroup R.decomp.subgroup R.decomp.normal R.decomp.fullyCharacteristic φ
        (R.decomp.evalNF (P.evalPattern π)) := by
  rw [R.subgroupOfGens_twistedSubgroupGens, SubgroupTransversal.evalNF_apply,
    P.patternTrans_apply]
  exact (twistedSubgroup_mul_left_of_mem R.decomp.subgroup R.decomp.normal
    R.decomp.fullyCharacteristic φ (R.decomp.evalCoords_mem _) _).symm

/-- `P.twistedConjTransNF j t` evaluates to `t_j * t_t * φ(t_j)⁻¹`. -/
theorem evalNF_twistedConjTransNF (R : Realizes P G φ S ω) (j t : Fin P.index) :
    R.decomp.evalNF (P.twistedConjTransNF j t) =
      R.decomp.trans j * R.decomp.trans t * (φ (R.decomp.trans j))⁻¹ := by
  rw [P.twistedConjTransNF_apply, R.evalNF_mulNormalForm, R.evalNF_transMul,
    R.evalNF_invNormalForm, R.evalNF_endoTrans]

end Realizes

/-! ### Definition 4.6: Permissible Tuples and `C(π)` -/

private def allFinFns {α : Type*} (xs : List α) : (k : ℕ) → List (Fin k → α)
  | 0 => [Fin.elim0]
  | k + 1 => xs.flatMap fun a ↦ (allFinFns xs k).map fun f ↦ Fin.cons a f

private theorem mem_allFinFns_iff {α : Type*} (xs : List α) :
    ∀ (k : ℕ) (f : Fin k → α), f ∈ allFinFns xs k ↔ ∀ i : Fin k, f i ∈ xs
  | 0, f => by
    simp only [allFinFns, List.mem_singleton]
    exact ⟨fun h i ↦ Fin.elim0 i, fun _ ↦ funext fun i ↦ Fin.elim0 i⟩
  | k + 1, f => by
    simp only [allFinFns, List.mem_flatMap, List.mem_map, mem_allFinFns_iff xs k]
    constructor
    · rintro ⟨a, ha, g, hg, rfl⟩ i
      exact Fin.cases ha hg i
    · intro hf
      refine ⟨f 0, hf 0, fun i ↦ f i.succ, fun i ↦ hf i.succ, ?_⟩
      funext i; exact Fin.cases rfl (fun _ ↦ rfl) i

private theorem nodup_allFinFns {α : Type*} {xs : List α} (hxs : xs.Nodup) :
    ∀ k : ℕ, (allFinFns xs k).Nodup
  | 0 => by simp [allFinFns]
  | k + 1 => by
    rw [allFinFns, List.nodup_flatMap]
    refine ⟨fun a _ ↦ (nodup_allFinFns hxs k).map fun g₁ g₂ h ↦ ?_,
      hxs.imp_of_mem fun {a b} _ _ hab ↦ List.disjoint_left.mpr fun f h₁ h₂ ↦ ?_⟩
    · funext i
      simpa using congrFun h i.succ
    · obtain ⟨g₁, _, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨g₂, _, hEq⟩ := List.mem_map.mp h₂
      have := congrFun hEq 0
      exact hab (by simpa using this.symm)

namespace VirtuallyAbelianPresentation

variable (P : VirtuallyAbelianPresentation)

/-- A `D`-tuple of patterns `πs` is *permissible* if each `πs j ∈ P.allPatterns` and
`t_j * t_{π_0} * φ(t_j)⁻¹` lies in the same `ℤ^n`-coset as `t_{π_j}` for all `j`. -/
def IsPermissible (πs : Fin P.index → List (Fin P.yGenList.length)) : Prop :=
  (∀ j : Fin P.index, πs j ∈ P.allPatterns) ∧
  ∀ j : Fin P.index,
    (P.twistedConjTransNF j (P.patternTrans (πs P.zeroTrans))).transIdx = P.patternTrans (πs j)

/-- Unfolding characterization of `IsPermissible`. -/
theorem isPermissible_iff (πs : Fin P.index → List (Fin P.yGenList.length)) :
    P.IsPermissible πs ↔
      (∀ j : Fin P.index, πs j ∈ P.allPatterns) ∧
      ∀ j : Fin P.index,
        (P.twistedConjTransNF j (P.patternTrans (πs P.zeroTrans))).transIdx =
          P.patternTrans (πs j) := Iff.rfl

/-- Decidability of `IsPermissible`. -/
instance instDecidablePredIsPermissible : DecidablePred P.IsPermissible :=
  fun πs ↦ decidable_of_iff' _ (P.isPermissible_iff πs)

/-- Computable duplicate-free list of all permissible `D`-tuples of patterns. -/
def permissibleTuples : List (Fin P.index → List (Fin P.yGenList.length)) :=
  (allFinFns P.allPatterns P.index).filter fun πs ↦ decide (P.IsPermissible πs)

/-- `P.permissibleTuples` has no duplicate entries. -/
theorem nodup_permissibleTuples : P.permissibleTuples.Nodup :=
  (nodup_allFinFns P.nodup_allPatterns P.index).filter _

/-- Membership characterization for `P.permissibleTuples`. -/
@[simp, grind =]
theorem mem_permissibleTuples_iff (πs : Fin P.index → List (Fin P.yGenList.length)) :
    πs ∈ P.permissibleTuples ↔ P.IsPermissible πs := by
  simp only [permissibleTuples, List.mem_filter, mem_allFinFns_iff, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Coordinate representation of the `D`-tuple set `C(πs)`. -/
def tupleCSet (πs : Fin P.index → List (Fin P.yGenList.length)) :
    Set ((j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ) :=
  {vs |
    (∀ j : Fin P.index,
      vs j ∈ P.uniqueCosetSet (P.twistedSubgroupGens (P.patternTrans (πs j))) (πs j)) ∧
    (∀ j : Fin P.index, ∃ z : Fin P.rank → ℤ,
      (P.wordMatrixA0 (πs j)).mulVec (fun r ↦ (vs j r : ℤ)) + P.wordVecB0 (πs j) =
        (P.wordMatrixA j (πs P.zeroTrans)).mulVec (fun r ↦ (vs P.zeroTrans r : ℤ)) +
        (P.conjMatrix j).mulVec (P.wordVecB0 (πs P.zeroTrans)) +
        (P.twistedConjTransNF j (P.patternTrans (πs P.zeroTrans))).coords +
        (P.twistedSubgroupMatrix (P.patternTrans (πs j))).mulVec z)}

/-- Unfolding characterization of `tupleCSet`. -/
theorem mem_tupleCSet_iff (πs : Fin P.index → List (Fin P.yGenList.length))
    (vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ) :
    vs ∈ P.tupleCSet πs ↔
      (∀ j : Fin P.index,
        vs j ∈ P.uniqueCosetSet (P.twistedSubgroupGens (P.patternTrans (πs j))) (πs j)) ∧
      (∀ j : Fin P.index, ∃ z : Fin P.rank → ℤ,
        (P.wordMatrixA0 (πs j)).mulVec (fun r ↦ (vs j r : ℤ)) + P.wordVecB0 (πs j) =
          (P.wordMatrixA j (πs P.zeroTrans)).mulVec (fun r ↦ (vs P.zeroTrans r : ℤ)) +
          (P.conjMatrix j).mulVec (P.wordVecB0 (πs P.zeroTrans)) +
          (P.twistedConjTransNF j (P.patternTrans (πs P.zeroTrans))).coords +
          (P.twistedSubgroupMatrix (P.patternTrans (πs j))).mulVec z) := Iff.rfl

end VirtuallyAbelianPresentation

/-! ### Lemma 4.7: Properties of `C(π)` under a Realization -/

namespace Realizes

variable {P : VirtuallyAbelianPresentation} {G : Type*} [Group G]
  {φ : G →* G} {S : Finset G} {ω : S → ℕ+}

/-- Characterization of `tupleCSet` in terms of `φ`-twisted conjugation by `ℤ^n t_j`. -/
theorem mem_tupleCSet_iff_twistedConj (R : Realizes P G φ S ω)
    {πs : Fin P.index → List (Fin P.yGenList.length)} (hperm : P.IsPermissible πs)
    (vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ) :
    vs ∈ P.tupleCSet πs ↔
      (∀ j : Fin P.index,
        vs j ∈ P.uniqueCosetSet (P.twistedSubgroupGens (P.patternTrans (πs j))) (πs j)) ∧
      (∀ j : Fin P.index,
        R.decomp.evalNF (P.evalPatternedWord (πs j) (vs j)) ∈
          twistedConjSet φ {y : G | ∃ x ∈ R.decomp.subgroup, y = x * R.decomp.trans j}
            {R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs P.zeroTrans))}) := by
  rw [P.mem_tupleCSet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  let g := R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs P.zeroTrans))
  let h := R.decomp.evalNF (P.evalPatternedWord (πs j) (vs j))
  have hnf_g : R.decomp.normalForm g =
      ⟨(P.wordMatrixA0 (πs P.zeroTrans)).mulVec (fun r ↦ (vs P.zeroTrans r : ℤ)) +
        P.wordVecB0 (πs P.zeroTrans), P.patternTrans (πs P.zeroTrans)⟩ := by
    rw [R.decomp.normalForm_evalNF, R.evalPatternedWord_eq]
  have hnf_h : R.decomp.normalForm h =
      ⟨(P.wordMatrixA0 (πs j)).mulVec (fun r ↦ (vs j r : ℤ)) + P.wordVecB0 (πs j),
        P.patternTrans (πs j)⟩ := by
    rw [R.decomp.normalForm_evalNF, R.evalPatternedWord_eq]
  have hcoords_g : R.decomp.coords g =
      (P.wordMatrixA0 (πs P.zeroTrans)).mulVec (fun r ↦ (vs P.zeroTrans r : ℤ)) +
        P.wordVecB0 (πs P.zeroTrans) := by
    rw [SubgroupTransversal.coords_apply, hnf_g]
  have htrans_g : R.decomp.transIdx g = P.patternTrans (πs P.zeroTrans) := by
    rw [SubgroupTransversal.transIdx_apply, hnf_g]
  have hcoords_h : R.decomp.coords h =
      (P.wordMatrixA0 (πs j)).mulVec (fun r ↦ (vs j r : ℤ)) + P.wordVecB0 (πs j) := by
    rw [SubgroupTransversal.coords_apply, hnf_h]
  have htrans_h : R.decomp.transIdx h = P.patternTrans (πs j) := by
    rw [SubgroupTransversal.transIdx_apply, hnf_h]
  let uNF := P.twistedConjTransNF j (P.patternTrans (πs P.zeroTrans))
  have hu_eq : R.decomp.trans j * R.decomp.transRep g * (φ (R.decomp.trans j))⁻¹ =
      R.decomp.evalNF uNF := by
    rw [SubgroupTransversal.transRep_apply, htrans_g, R.evalNF_twistedConjTransNF]
  have hnf_u : R.decomp.normalForm (R.decomp.evalNF uNF) = uNF := R.decomp.normalForm_evalNF uNF
  have htrans_u : R.decomp.transIdx (R.decomp.evalNF uNF) = P.patternTrans (πs j) := by
    rw [SubgroupTransversal.transIdx_apply, hnf_u]; exact hperm.2 j
  have hcoords_u : R.decomp.coords (R.decomp.evalNF uNF) = uNF.coords := by
    rw [SubgroupTransversal.coords_apply, hnf_u]
  have hH_u : twistedSubgroup R.decomp.subgroup R.decomp.normal R.decomp.fullyCharacteristic φ
      (R.decomp.evalNF uNF) =
      twistedSubgroup R.decomp.subgroup R.decomp.normal R.decomp.fullyCharacteristic φ
        (R.decomp.trans (P.patternTrans (πs j))) := by
    rw [SubgroupTransversal.evalNF_apply, hperm.2 j]
    exact twistedSubgroup_mul_left_of_mem R.decomp.subgroup R.decomp.normal
      R.decomp.fullyCharacteristic φ (R.decomp.evalCoords_mem _) _
  have hconj_g : R.decomp.trans j * R.decomp.evalCoords (R.decomp.coords g) *
      (R.decomp.trans j)⁻¹ =
      R.decomp.evalCoords
        ((P.wordMatrixA j (πs P.zeroTrans)).mulVec (fun r ↦ (vs P.zeroTrans r : ℤ)) +
          (P.conjMatrix j).mulVec (P.wordVecB0 (πs P.zeroTrans))) := by
    rw [← R.evalCoords_conjMatrix, hcoords_g, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← P.wordMatrixA_apply]
  rw [mem_twistedConjSet_coset_iff R.decomp φ j g h, hu_eq, htrans_h, htrans_u,
    and_iff_right rfl, hH_u, hcoords_u, hconj_g, ← R.subgroupOfGens_twistedSubgroupGens]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨R.decomp.evalCoords ((P.twistedSubgroupMatrix (P.patternTrans (πs j))).mulVec z),
      ?_, ?_⟩
    · rw [R.evalCoords_mem_subgroupOfGens_iff]
      refine ⟨z, fun i ↦ ?_⟩
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    · rw [← R.decomp.evalCoords_add, ← R.decomp.evalCoords_add, hcoords_h, hz]
      congr 1; abel
  · rintro ⟨w, hw, heq⟩
    obtain ⟨v, rfl⟩ := R.decomp.exists_evalCoords_eq (R.subgroupOfGens_le _ hw)
    obtain ⟨z, hz⟩ := (R.evalCoords_mem_subgroupOfGens_iff _ v).mp hw
    have hv : v = (P.twistedSubgroupMatrix (P.patternTrans (πs j))).mulVec z := by
      funext i
      rw [hz i, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    rw [hv, ← R.decomp.evalCoords_add, ← R.decomp.evalCoords_add] at heq
    have hvec := R.decomp.evalCoords_injective heq
    rw [hcoords_h] at hvec
    refine ⟨z, ?_⟩
    rw [hvec]; abel

/-- All components of a tuple in `C(πs)` represent the same `φ`-twisted conjugacy class. -/
theorem tupleCSet_same_twistedConjClass (R : Realizes P G φ S ω)
    {πs : Fin P.index → List (Fin P.yGenList.length)} (hperm : P.IsPermissible πs)
    {vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ} (hvs : vs ∈ P.tupleCSet πs)
    (j : Fin P.index) :
    MonoidHom.IsTwistedConj φ
      (R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs P.zeroTrans)))
      (R.decomp.evalNF (P.evalPatternedWord (πs j) (vs j))) := by
  have hmem := ((R.mem_tupleCSet_iff_twistedConj hperm vs).mp hvs).2 j
  obtain ⟨b, _, hb⟩ := (mem_twistedConjSet_singleton_iff φ _ _ _).mp hmem
  exact (MonoidHom.isTwistedConj_iff φ).mpr ⟨b, by rwa [MonoidHom.twistedConj_def]⟩

/-- The weight of the twisted conjugacy class represented by a tuple in `C(πs)` equals the
minimum patterned-word weight across its `D` components. -/
theorem classWeight_of_mem_tupleCSet (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤)
    {πs : Fin P.index → List (Fin P.yGenList.length)} (hperm : P.IsPermissible πs)
    {vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ} (hvs : vs ∈ P.tupleCSet πs) :
    classWeight S ω φ
        (MonoidHom.TwistedConjClasses.mk φ
          (R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs P.zeroTrans)))) =
      Finset.univ.inf' ⟨P.zeroTrans, Finset.mem_univ _⟩
        (fun j ↦ P.weightPatternedWord (πs j) (vs j)) := by
  let g₀ := R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs P.zeroTrans))
  let g : Fin P.index → G := fun j ↦ R.decomp.evalNF (P.evalPatternedWord (πs j) (vs j))
  have htw := (R.mem_tupleCSet_iff_twistedConj hperm vs).mp hvs
  have hcoset_wt : ∀ j : Fin P.index,
      P.weightPatternedWord (πs j) (vs j) =
        subsetWeight S ω
          (twistedConjSet φ {y : G | ∃ x ∈ R.decomp.subgroup, y = x * R.decomp.trans j} {g₀}) := by
    intro j
    let a := R.decomp.trans j * g₀ * (φ (R.decomp.trans j))⁻¹
    have hgj_mem := htw.2 j
    rw [twistedConjSet_coset_eq_twistedSubgroup_coset R.decomp.subgroup R.decomp.normal
      R.decomp.fullyCharacteristic φ (R.decomp.trans j) g₀] at hgj_mem ⊢
    obtain ⟨h₀, hh₀, hgj_eq⟩ := hgj_mem
    have hH_eq : twistedSubgroup R.decomp.subgroup R.decomp.normal
        R.decomp.fullyCharacteristic φ a =
        R.subgroupOfGens (P.twistedSubgroupGens (P.patternTrans (πs j))) := by
      rw [R.subgroupOfGens_twistedSubgroupGens]
      have hmulN : g j * a⁻¹ ∈ R.decomp.subgroup := by
        dsimp only [g, a]
        rw [hgj_eq, mul_inv_cancel_right]
        exact twistedSubgroup_le R.decomp.subgroup R.decomp.normal
          R.decomp.fullyCharacteristic φ a hh₀
      have hH_ga := twistedSubgroup_eq_of_mul_inv_mem R.decomp.subgroup R.decomp.normal
        R.decomp.fullyCharacteristic φ hmulN
      rw [← hH_ga]
      change twistedSubgroup _ _ _ φ (R.decomp.evalNF (P.evalPatternedWord (πs j) (vs j))) = _
      rw [R.evalPatternedWord_eq, SubgroupTransversal.evalNF_apply]
      exact twistedSubgroup_mul_left_of_mem R.decomp.subgroup R.decomp.normal
        R.decomp.fullyCharacteristic φ (R.decomp.evalCoords_mem _) _
    have hset_eq : {y : G | ∃ h ∈ R.subgroupOfGens (P.twistedSubgroupGens (P.patternTrans (πs j))),
          y = h * g j} =
        {y : G | ∃ h ∈ twistedSubgroup R.decomp.subgroup R.decomp.normal
          R.decomp.fullyCharacteristic φ a, y = h * a} := by
      ext y; simp only [Set.mem_ofPred_eq, hH_eq]
      rw [hH_eq] at hh₀
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨h * h₀, (R.subgroupOfGens _).mul_mem hh hh₀,
          by dsimp only [g, a]; rw [hgj_eq]; group⟩
      · rintro ⟨h, hh, rfl⟩
        refine ⟨h * h₀⁻¹, (R.subgroupOfGens _).mul_mem hh ((R.subgroupOfGens _).inv_mem hh₀), ?_⟩
        dsimp only [g, a]; rw [hgj_eq]; group
    rw [← hset_eq]
    exact R.weightPatternedWord_eq_subsetWeight_of_mem_uniqueCosetSet hgen _ (hperm.1 j) (htw.1 j)
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun j _ ↦ ?_
    have hmk : MonoidHom.TwistedConjClasses.mk φ (g j) = MonoidHom.TwistedConjClasses.mk φ g₀ :=
      MonoidHom.TwistedConjClasses.mk_eq_mk_iff.mpr
        (R.tupleCSet_same_twistedConjClass hperm hvs j).symm
    rw [← hmk]
    refine (classWeight_le_elemWeight S ω φ (g j)).trans ?_
    dsimp only [g]
    rw [P.evalPatternedWord_apply, P.weightPatternedWord_apply]
    exact R.elemWeight_le_weightNFList hgen (P.patternedWordList (πs j) (vs j))
      (fun u hu ↦ P.mem_patternedWordList_mem_extGenList _ _ hu)
  · obtain ⟨h, hmk, hwt⟩ := exists_rep_eq_classWeight S ω φ
      (MonoidHom.TwistedConjClasses.mk φ g₀)
    have htc : MonoidHom.IsTwistedConj φ g₀ h :=
      (MonoidHom.TwistedConjClasses.mk_eq_mk_iff.mp hmk).symm
    have hmem : h ∈ ⋃ j : Fin P.index,
        twistedConjSet φ {y : G | ∃ x ∈ R.decomp.subgroup, y = x * R.decomp.trans j} {g₀} := by
      rw [← twistedConj_eq_iUnion_twistedConjSet R.decomp φ g₀]; exact htc
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
    refine (Finset.inf'_le (f := fun k ↦ P.weightPatternedWord (πs k) (vs k))
      (Finset.mem_univ j)).trans ?_
    rw [hcoset_wt j, ← hwt]
    exact subsetWeight_le_elemWeight ω hj

/-- Every element `g : G` is represented by some permissible tuple `(πs, vs)` with
`vs ∈ P.tupleCSet πs` whose components realize the cosets `${}^{\mathbb{Z}^n t_j, \varphi}\{g\}`. -/
theorem exists_tupleCSet_of_elem (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤) (g : G) :
    ∃ (πs : Fin P.index → List (Fin P.yGenList.length))
      (vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ),
      P.IsPermissible πs ∧ vs ∈ P.tupleCSet πs ∧
      (∀ j : Fin P.index,
        R.decomp.evalNF (P.evalPatternedWord (πs j) (vs j)) ∈
          twistedConjSet φ {y : G | ∃ x ∈ R.decomp.subgroup, y = x * R.decomp.trans j} {g}) ∧
      MonoidHom.IsTwistedConj φ g
        (R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs P.zeroTrans))) := by
  let a : Fin P.index → G := fun j ↦ R.decomp.trans j * g * (φ (R.decomp.trans j))⁻¹
  let tIdx : Fin P.index → Fin P.index := fun j ↦ R.decomp.transIdx (a j)
  let rep : (j : Fin P.index) → Σ π : List (Fin P.yGenList.length), Fin (P.patternDim π) → ℕ :=
    fun j ↦ (R.existsUnique_uniqueCosetSet hgen (P.twistedSubgroupGens (tIdx j)) (a j)).choose
  let πs : Fin P.index → List (Fin P.yGenList.length) := fun j ↦ (rep j).1
  let vs : (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ := fun j ↦ (rep j).2
  have hrep : ∀ j : Fin P.index,
      πs j ∈ P.allPatterns ∧
      vs j ∈ P.uniqueCosetSet (P.twistedSubgroupGens (tIdx j)) (πs j) ∧
      R.decomp.evalNF (P.evalPatternedWord (πs j) (vs j)) * (a j)⁻¹ ∈
        R.subgroupOfGens (P.twistedSubgroupGens (tIdx j)) := fun j ↦
    (R.existsUnique_uniqueCosetSet hgen (P.twistedSubgroupGens (tIdx j)) (a j)).choose_spec.1
  have ht_eq : ∀ j : Fin P.index, P.patternTrans (πs j) = tIdx j := by
    intro j
    have hmulN : R.decomp.evalNF (P.evalPatternedWord (πs j) (vs j)) * (a j)⁻¹ ∈
        R.decomp.subgroup := R.subgroupOfGens_le _ (hrep j).2.2
    have hti := (R.decomp.transIdx_eq_iff _ _).mpr hmulN
    rw [R.evalPatternedWord_eq, SubgroupTransversal.transIdx_apply,
      R.decomp.normalForm_evalNF] at hti
    exact hti
  have ha0 : a P.zeroTrans = g := by
    simp [a, R.trans_zeroTrans]
  have hperm : P.IsPermissible πs := by
    refine ⟨fun j ↦ (hrep j).1, fun j ↦ ?_⟩
    rw [ht_eq j, ht_eq P.zeroTrans]
    have ht0 : tIdx P.zeroTrans = R.decomp.transIdx g := by simp [tIdx, ha0]
    rw [ht0]
    have hmulN : R.decomp.evalNF (P.twistedConjTransNF j (R.decomp.transIdx g)) * (a j)⁻¹ ∈
        R.decomp.subgroup := by
      rw [R.evalNF_twistedConjTransNF]
      have hg : g = R.decomp.evalCoords (R.decomp.coords g) *
          R.decomp.trans (R.decomp.transIdx g) := by
        rw [← SubgroupTransversal.transRep_apply, R.decomp.evalCoords_mul_transRep]
      have hcalc : (R.decomp.trans j * R.decomp.trans (R.decomp.transIdx g) *
          (φ (R.decomp.trans j))⁻¹) * (a j)⁻¹ =
          (R.decomp.trans j * R.decomp.evalCoords (R.decomp.coords g) *
            (R.decomp.trans j)⁻¹)⁻¹ := by
        have haj : a j = R.decomp.trans j *
            (R.decomp.evalCoords (R.decomp.coords g) * R.decomp.trans (R.decomp.transIdx g)) *
            (φ (R.decomp.trans j))⁻¹ := by
          dsimp only [a]; rw [← hg]
        rw [haj]
        group
      rw [hcalc]
      exact R.decomp.subgroup.inv_mem
        (R.decomp.normal.conj_mem _ (R.decomp.evalCoords_mem _) (R.decomp.trans j))
    have hti := (R.decomp.transIdx_eq_iff _ _).mpr hmulN
    simpa [SubgroupTransversal.transIdx_apply, R.decomp.normalForm_evalNF, tIdx] using hti
  have hmem_g : ∀ j : Fin P.index,
      R.decomp.evalNF (P.evalPatternedWord (πs j) (vs j)) ∈
        twistedConjSet φ {y : G | ∃ x ∈ R.decomp.subgroup, y = x * R.decomp.trans j} {g} := by
    intro j
    rw [twistedConjSet_coset_eq_twistedSubgroup_coset R.decomp.subgroup R.decomp.normal
      R.decomp.fullyCharacteristic φ (R.decomp.trans j) g]
    have hH_a : twistedSubgroup R.decomp.subgroup R.decomp.normal R.decomp.fullyCharacteristic φ
        (a j) = R.subgroupOfGens (P.twistedSubgroupGens (tIdx j)) := by
      rw [R.subgroupOfGens_twistedSubgroupGens]
      conv_lhs => rw [← R.decomp.evalCoords_mul_transRep (a j)]
      rw [SubgroupTransversal.transRep_apply]
      exact twistedSubgroup_mul_left_of_mem R.decomp.subgroup R.decomp.normal
        R.decomp.fullyCharacteristic φ (R.decomp.evalCoords_mem _) _
    refine ⟨R.decomp.evalNF (P.evalPatternedWord (πs j) (vs j)) * (a j)⁻¹,
      hH_a.symm ▸ (hrep j).2.2, by dsimp only [a]; group⟩
  have hmem0_sub : R.decomp.evalNF (P.evalPatternedWord (πs P.zeroTrans) (vs P.zeroTrans)) ∈
      twistedConjSet φ (R.decomp.subgroup : Set G) {g} := by
    have h0 := hmem_g P.zeroTrans
    simpa [R.trans_zeroTrans] using h0
  have hvs : vs ∈ P.tupleCSet πs := by
    rw [R.mem_tupleCSet_iff_twistedConj hperm]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [ht_eq j]; exact (hrep j).2.1
    · rw [← twistedConjSet_eq_of_mem_twistedConjSet_subgroup R.decomp.subgroup R.decomp.normal φ
        hmem0_sub (R.decomp.trans j)]
      exact hmem_g j
  refine ⟨πs, vs, hperm, hvs, hmem_g, ?_⟩
  obtain ⟨b, _, hb⟩ := (mem_twistedConjSet_singleton_iff φ _ _ _).mp hmem0_sub
  exact (MonoidHom.isTwistedConj_iff φ).mpr ⟨b, by rwa [MonoidHom.twistedConj_def]⟩

/-- Uniqueness of the permissible representative tuple `(πs, vs)` determined by the coset family
`j ↦ {}^{ℤ^n t_j, φ} {g}`. -/
theorem tupleCSet_unique_of_mem_twistedConjSet (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤)
    {πs₁ πs₂ : Fin P.index → List (Fin P.yGenList.length)}
    (hperm₁ : P.IsPermissible πs₁) (hperm₂ : P.IsPermissible πs₂)
    {vs₁ : (j : Fin P.index) → Fin (P.patternDim (πs₁ j)) → ℕ}
    {vs₂ : (j : Fin P.index) → Fin (P.patternDim (πs₂ j)) → ℕ}
    (hvs₁ : vs₁ ∈ P.tupleCSet πs₁) (hvs₂ : vs₂ ∈ P.tupleCSet πs₂)
    {g : G}
    (hg₁ : ∀ j : Fin P.index,
      R.decomp.evalNF (P.evalPatternedWord (πs₁ j) (vs₁ j)) ∈
        twistedConjSet φ {y : G | ∃ x ∈ R.decomp.subgroup, y = x * R.decomp.trans j} {g})
    (hg₂ : ∀ j : Fin P.index,
      R.decomp.evalNF (P.evalPatternedWord (πs₂ j) (vs₂ j)) ∈
        twistedConjSet φ {y : G | ∃ x ∈ R.decomp.subgroup, y = x * R.decomp.trans j} {g}) :
    (⟨πs₁, vs₁⟩ : Σ πs : Fin P.index → List (Fin P.yGenList.length),
      (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ) = ⟨πs₂, vs₂⟩ := by
  have hcomp : ∀ j : Fin P.index,
      (⟨πs₁ j, vs₁ j⟩ : Σ π : List (Fin P.yGenList.length), Fin (P.patternDim π) → ℕ) =
        ⟨πs₂ j, vs₂ j⟩ := by
    intro j
    let a := R.decomp.trans j * g * (φ (R.decomp.trans j))⁻¹
    let tIdx := R.decomp.transIdx a
    have hH_a : twistedSubgroup R.decomp.subgroup R.decomp.normal R.decomp.fullyCharacteristic φ a =
        R.subgroupOfGens (P.twistedSubgroupGens tIdx) := by
      rw [R.subgroupOfGens_twistedSubgroupGens]
      conv_lhs => rw [← R.decomp.evalCoords_mul_transRep a]
      rw [SubgroupTransversal.transRep_apply]
      exact twistedSubgroup_mul_left_of_mem R.decomp.subgroup R.decomp.normal
        R.decomp.fullyCharacteristic φ (R.decomp.evalCoords_mem _) _
    have hspec : ∀ {π : List (Fin P.yGenList.length)} {v : Fin (P.patternDim π) → ℕ},
        π ∈ P.allPatterns →
        v ∈ P.uniqueCosetSet (P.twistedSubgroupGens (P.patternTrans π)) π →
        R.decomp.evalNF (P.evalPatternedWord π v) ∈
          twistedConjSet φ {y : G | ∃ x ∈ R.decomp.subgroup, y = x * R.decomp.trans j} {g} →
        π ∈ P.allPatterns ∧
        v ∈ P.uniqueCosetSet (P.twistedSubgroupGens tIdx) π ∧
        R.decomp.evalNF (P.evalPatternedWord π v) * a⁻¹ ∈
          R.subgroupOfGens (P.twistedSubgroupGens tIdx) := by
      intro π v hπ hv hmem
      rw [twistedConjSet_coset_eq_twistedSubgroup_coset R.decomp.subgroup R.decomp.normal
        R.decomp.fullyCharacteristic φ (R.decomp.trans j) g] at hmem
      obtain ⟨h₀, hh₀, heq⟩ := hmem
      have hmulH : R.decomp.evalNF (P.evalPatternedWord π v) * a⁻¹ ∈
          R.subgroupOfGens (P.twistedSubgroupGens tIdx) := by
        rw [heq, mul_inv_cancel_right, ← hH_a]; exact hh₀
      have ht : P.patternTrans π = tIdx := by
        have hti := (R.decomp.transIdx_eq_iff _ _).mpr (R.subgroupOfGens_le _ hmulH)
        rw [R.evalPatternedWord_eq, SubgroupTransversal.transIdx_apply,
          R.decomp.normalForm_evalNF] at hti
        exact hti
      exact ⟨hπ, ht ▸ hv, hmulH⟩
    exact (R.existsUnique_uniqueCosetSet hgen (P.twistedSubgroupGens tIdx) a).unique
      (hspec (hperm₁.1 j) (hvs₁.1 j) (hg₁ j)) (hspec (hperm₂.1 j) (hvs₂.1 j) (hg₂ j))
  have hπ : πs₁ = πs₂ := funext fun j ↦ congrArg Sigma.fst (hcomp j)
  subst hπ
  congr 1
  funext j
  exact eq_of_heq (Sigma.mk.inj (hcomp j)).2

/-- Two permissible tuples in `C(πs₁)` and `C(πs₂)` generating the exact same `D`-indexed family
of twisted-conjugacy cosets `${}^{\mathbb{Z}^n t_j, \varphi}\{\cdot\}$` must be identical. -/
theorem tupleCSet_unique_of_same_coset_family (R : Realizes P G φ S ω)
    (hgen : Submonoid.closure (S : Set G) = ⊤)
    {πs₁ πs₂ : Fin P.index → List (Fin P.yGenList.length)}
    (hperm₁ : P.IsPermissible πs₁) (hperm₂ : P.IsPermissible πs₂)
    {vs₁ : (j : Fin P.index) → Fin (P.patternDim (πs₁ j)) → ℕ}
    {vs₂ : (j : Fin P.index) → Fin (P.patternDim (πs₂ j)) → ℕ}
    (hvs₁ : vs₁ ∈ P.tupleCSet πs₁) (hvs₂ : vs₂ ∈ P.tupleCSet πs₂)
    (hsame : ∀ j : Fin P.index,
      twistedConjSet φ {y : G | ∃ x ∈ R.decomp.subgroup, y = x * R.decomp.trans j}
        {R.decomp.evalNF (P.evalPatternedWord (πs₁ P.zeroTrans) (vs₁ P.zeroTrans))} =
      twistedConjSet φ {y : G | ∃ x ∈ R.decomp.subgroup, y = x * R.decomp.trans j}
        {R.decomp.evalNF (P.evalPatternedWord (πs₂ P.zeroTrans) (vs₂ P.zeroTrans))}) :
    (⟨πs₁, vs₁⟩ : Σ πs : Fin P.index → List (Fin P.yGenList.length),
      (j : Fin P.index) → Fin (P.patternDim (πs j)) → ℕ) = ⟨πs₂, vs₂⟩ := by
  exact R.tupleCSet_unique_of_mem_twistedConjSet hgen hperm₁ hperm₂ hvs₁ hvs₂
    (g := R.decomp.evalNF (P.evalPatternedWord (πs₁ P.zeroTrans) (vs₁ P.zeroTrans)))
    ((R.mem_tupleCSet_iff_twistedConj hperm₁ vs₁).mp hvs₁).2
    (fun j ↦ (hsame j) ▸ ((R.mem_tupleCSet_iff_twistedConj hperm₂ vs₂).mp hvs₂).2 j)

end Realizes

/-! ### Lemma 4.8: Computable Polyhedral Description of `C(π)` -/

namespace VirtuallyAbelianPresentation

variable (P : VirtuallyAbelianPresentation)

/-- Computable polyhedral description of `φ_{\bm{π}}(C(\bm{π})) ⊆ ℤ^{m_{\bm{π}}}`. -/
def tupleCDesc (πs : Fin P.index → List (Fin P.yGenList.length)) :
    PolyhedralSet.Desc (P.productPatternDim πs) :=
  let cosetPart : PolyhedralSet.Desc (P.productPatternDim πs) :=
    PolyhedralSet.Desc.listInter ((List.finRange P.index).map fun j ↦
      (P.uniqueCosetDesc (P.twistedSubgroupGens (P.patternTrans (πs j))) (πs j)).preimage
        (P.blockProjMatrix πs j) 0)
  let eqPart (j : Fin P.index) : PolyhedralSet.Desc (P.productPatternDim πs) :=
    (PolyhedralSet.Desc.listInter ((List.finRange P.rank).map fun i ↦
      PolyhedralSet.Desc.ofConstraint (PolyhedralSet.ElementaryConstraint.eq
        (Fin.append
          (fun m ↦ (P.wordMatrixA0 (πs j) * P.blockProjMatrix πs j) i m -
            (P.wordMatrixA j (πs P.zeroTrans) * P.blockProjMatrix πs P.zeroTrans) i m)
          (fun l ↦ -P.twistedSubgroupMatrix (P.patternTrans (πs j)) i l))
        (((P.conjMatrix j).mulVec (P.wordVecB0 (πs P.zeroTrans))) i +
          (P.twistedConjTransNF j (P.patternTrans (πs P.zeroTrans))).coords i -
          P.wordVecB0 (πs j) i)))).projectFirst (P.productPatternDim πs) P.rank
  cosetPart.inter (PolyhedralSet.Desc.listInter ((List.finRange P.index).map eqPart))

/-- `(P.tupleCDesc πs).toSet` equals the integer product embedding of `P.tupleCSet πs`. -/
theorem toSet_tupleCDesc (πs : Fin P.index → List (Fin P.yGenList.length)) :
    (P.tupleCDesc πs).toSet =
      (fun vs m ↦ (P.productPhi πs vs m : ℤ)) '' P.tupleCSet πs := by
  ext u
  simp only [tupleCDesc, PolyhedralSet.Desc.toSet_inter, PolyhedralSet.Desc.toSet_listInter,
    Set.mem_inter_iff, Set.mem_iInter, List.mem_map, List.mem_finRange, true_and, Set.mem_image]
  have heq_row : ∀ (j : Fin P.index) (i : Fin P.rank)
      (vs : (k : Fin P.index) → Fin (P.patternDim (πs k)) → ℕ) (z : Fin P.rank → ℤ),
      (∑ t : Fin (P.productPatternDim πs + P.rank),
        Fin.append
          (fun m ↦ (P.wordMatrixA0 (πs j) * P.blockProjMatrix πs j) i m -
            (P.wordMatrixA j (πs P.zeroTrans) * P.blockProjMatrix πs P.zeroTrans) i m)
          (fun l ↦ -P.twistedSubgroupMatrix (P.patternTrans (πs j)) i l) t *
          Fin.append (fun m ↦ (P.productPhi πs vs m : ℤ)) z t) =
      (P.wordMatrixA0 (πs j)).mulVec (fun r ↦ (vs j r : ℤ)) i -
        (P.wordMatrixA j (πs P.zeroTrans)).mulVec (fun r ↦ (vs P.zeroTrans r : ℤ)) i -
        (P.twistedSubgroupMatrix (P.patternTrans (πs j))).mulVec z i := by
    intro j i vs z
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, sub_mul, neg_mul, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    have h1 : ∑ m : Fin (P.productPatternDim πs),
        (P.wordMatrixA0 (πs j) * P.blockProjMatrix πs j) i m * (P.productPhi πs vs m : ℤ) =
        (P.wordMatrixA0 (πs j)).mulVec (fun r ↦ (vs j r : ℤ)) i := by
      change ((P.wordMatrixA0 (πs j) * P.blockProjMatrix πs j).mulVec
        (fun m ↦ (P.productPhi πs vs m : ℤ))) i = _
      rw [← Matrix.mulVec_mulVec, P.blockProjMatrix_mulVec_productPhi]
    have h2 : ∑ m : Fin (P.productPatternDim πs),
        (P.wordMatrixA j (πs P.zeroTrans) * P.blockProjMatrix πs P.zeroTrans) i m *
          (P.productPhi πs vs m : ℤ) =
        (P.wordMatrixA j (πs P.zeroTrans)).mulVec (fun r ↦ (vs P.zeroTrans r : ℤ)) i := by
      change ((P.wordMatrixA j (πs P.zeroTrans) * P.blockProjMatrix πs P.zeroTrans).mulVec
        (fun m ↦ (P.productPhi πs vs m : ℤ))) i = _
      rw [← Matrix.mulVec_mulVec, P.blockProjMatrix_mulVec_productPhi]
    have h3 : ∑ l : Fin P.rank, P.twistedSubgroupMatrix (P.patternTrans (πs j)) i l * z l =
        (P.twistedSubgroupMatrix (P.patternTrans (πs j))).mulVec z i := rfl
    rw [h1, h2, h3]; ring
  constructor
  · rintro ⟨hcoset, heqs⟩
    have hblock : ∀ j : Fin P.index,
        ∃ v ∈ P.uniqueCosetSet (P.twistedSubgroupGens (P.patternTrans (πs j))) (πs j),
          (fun r ↦ (v r : ℤ)) = (P.blockProjMatrix πs j).mulVec u := by
      intro j
      have hj := hcoset _ ⟨j, rfl⟩
      rw [PolyhedralSet.Desc.toSet_preimage, Set.mem_preimage, add_zero,
        P.toSet_uniqueCosetDesc] at hj
      exact hj
    choose vs hvsU hvsEq using hblock
    have hu_eq : (fun m ↦ (P.productPhi πs vs m : ℤ)) = u := by
      funext m
      let p := (finSigmaFinEquiv (n := fun k ↦ P.patternDim (πs k))).symm m
      have hm : m = finSigmaFinEquiv (n := fun k ↦ P.patternDim (πs k)) p :=
        ((finSigmaFinEquiv (n := fun k ↦ P.patternDim (πs k))).apply_symm_apply m).symm
      conv_lhs => rw [hm]
      rw [P.productPhi_apply_finSigmaFinEquiv]
      have hpr := congrFun (hvsEq p.1) p.2
      rw [P.blockProjMatrix_mulVec] at hpr
      rw [hpr, ← hm]
    refine ⟨vs, ⟨hvsU, fun j ↦ ?_⟩, hu_eq⟩
    have hj := heqs _ ⟨j, rfl⟩
    rw [PolyhedralSet.Desc.toSet_projectFirst, Set.mem_ofPred_eq] at hj
    obtain ⟨z, hz⟩ := hj
    simp only [PolyhedralSet.Desc.toSet_listInter, Set.mem_iInter, List.mem_map,
      List.mem_finRange, true_and] at hz
    refine ⟨z, funext fun i ↦ ?_⟩
    have hi := hz _ ⟨i, rfl⟩
    rw [PolyhedralSet.Desc.toSet_ofConstraint, PolyhedralSet.ElementaryConstraint.toSet_eq,
      Set.mem_ofPred_eq] at hi
    rw [← hu_eq, heq_row j i vs z] at hi
    simp only [Pi.add_apply]
    linarith
  · rintro ⟨vs, ⟨hvsU, hvsEq⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨j, rfl⟩
      rw [PolyhedralSet.Desc.toSet_preimage, Set.mem_preimage, add_zero,
        P.toSet_uniqueCosetDesc]
      refine ⟨vs j, hvsU j, ?_⟩
      rw [P.blockProjMatrix_mulVec_productPhi]
    · rintro _ ⟨j, rfl⟩
      rw [PolyhedralSet.Desc.toSet_projectFirst, Set.mem_ofPred_eq]
      obtain ⟨z, hz⟩ := hvsEq j
      refine ⟨z, ?_⟩
      simp only [PolyhedralSet.Desc.toSet_listInter, Set.mem_iInter, List.mem_map,
        List.mem_finRange, true_and]
      rintro _ ⟨i, rfl⟩
      rw [PolyhedralSet.Desc.toSet_ofConstraint, PolyhedralSet.ElementaryConstraint.toSet_eq,
        Set.mem_ofPred_eq, heq_row j i vs z]
      have hi := congrFun hz i
      simp only [Pi.add_apply] at hi
      linarith

/-- The integer product embedding `φ_{\bm{π}}(C(\bm{π}))` is polyhedral. -/
theorem isPolyhedral_tupleCSet (πs : Fin P.index → List (Fin P.yGenList.length)) :
    PolyhedralSet.IsPolyhedral
      ((fun vs m ↦ (P.productPhi πs vs m : ℤ)) '' P.tupleCSet πs) := by
  rw [← P.toSet_tupleCDesc πs]
  exact (P.tupleCDesc πs).isPolyhedral_toSet

end VirtuallyAbelianPresentation

end Papers.arxiv_2410_18753
