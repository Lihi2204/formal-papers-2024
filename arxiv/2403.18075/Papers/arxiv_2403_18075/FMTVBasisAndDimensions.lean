module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.LowWeightFMTVValues
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Conjecture 3.11 Low-Weight Generation, Weight-5 Disproofs, and Dimension Conjectures

This module formalizes the low-weight generation property of Conjecture 3.11 (`1 ≤ w ≤ 6`),
the conditional weight-$5$ disproofs for `main.tex` lines 801 and 813, and the open conjectures
and general dimension bounds from Sections 3 and 5 of Jianqiang Zhao, *Finite and Symmetric Euler
Sums and Finite and Symmetric (Alternating) Multiple $T$-Values* (`arXiv:2403.18075v1`,
*Axioms* 2024, 13(4), 210):

1. Open conjectures: Conjecture 3.11 (`FESBasisConjecture`), Conjecture 3.12
   (`ZlobinEulerSumBasisConjecture`), Conjecture 3.18 (`OddWeightUnitFMTVConjecture`),
   Conjecture 3.19 (`EvenWeightUnitFMSVConjecture`), Conjecture--Principle--Philosophy 5.1
   (`ConjecturePrinciplePhilosophy`), and Conjecture 5.2 (`DimFMTVConjecture`).
2. Proof (`main.tex` line 777) that Conjecture 3.11's Fibonacci family spans $\mathsf{FES}_w$ for
   all $1 \le w \le 6$ (`span_range_fesBasisElement_eq_fesSubspace`).
3. Conditional disproofs under `FESBasisConjecture` of the literal displayed identity for
   $T_{\mathcal{A}}(1, 2, 2)$ (`main.tex` line 801) and the literal weight-$5$ generating set
   in `main.tex` line 813 (see `Papers/arxiv-2403.18075/README.md`, `## Formalization Notes`).
4. General upper bound $\dim_{\mathbb{Q}} \mathsf{FAMTV}_w \le 2 \cdot 3^{w-1}$ for all $w \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

/-! ### Section 3: Conjectures, Weight-5 Disproofs, and General Dimension Bounds -/

section ConjecturesAndDimensions

/-- Indexing set for the conjectured basis of $\mathsf{FES}_w$ (Conjecture 3.11): tuples
$(b_2, \dots, b_{d+1}) \in \{1, 2\}^d$ ($d \ge 0$) with $1 + \sum b_j = w$. -/
def FESBasisIndex (w : ℕ) : Type :=
  {b : List ℕ // (∀ x ∈ b, x = 1 ∨ x = 2) ∧ 1 + b.sum = w}

/-- Bijection $\mathrm{FESBasisIndex}(w) \simeq \mathrm{Fin}(F_{w-1})$ where
$F_{w-1} = \mathrm{Nat.fib}\,w$ for all $w \ge 1$. -/
theorem exists_equiv_fesBasisIndex_fin :
    ∀ (w : ℕ), 1 ≤ w → Nonempty (FESBasisIndex w ≃ Fin (Nat.fib w))
  | 0, hw => by omega
  | 1, _ =>
      ⟨{ toFun := fun _ ↦ ⟨0, by simp⟩
         invFun := fun _ ↦ ⟨[], by simp⟩
         left_inv := fun ⟨b, hb, hsum⟩ ↦ by
           cases b with
           | nil => rfl
           | cons x xs =>
             have hx := hb x List.mem_cons_self
             simp only [List.sum_cons] at hsum
             omega
         right_inv := fun x ↦ Fin.ext (by have hx : x.1 < 1 := x.isLt; simp; omega) }⟩
  | 2, _ =>
      ⟨{ toFun := fun _ ↦ ⟨0, by simp⟩
         invFun := fun _ ↦ ⟨[1], by simp⟩
         left_inv := fun ⟨b, hb, hsum⟩ ↦ by
           cases b with
           | nil => simp at hsum
           | cons x xs =>
             have hx := hb x List.mem_cons_self
             simp only [List.sum_cons] at hsum
             rcases hx with rfl | rfl
             · cases xs with
               | nil => rfl
               | cons y ys =>
                 have hy := hb y (List.mem_cons_of_mem _ List.mem_cons_self)
                 simp only [List.sum_cons] at hsum
                 omega
             · omega
         right_inv := fun x ↦ Fin.ext (by have hx : x.1 < 1 := x.isLt; simp; omega) }⟩
  | m + 3, _ => by
      obtain ⟨e1⟩ := exists_equiv_fesBasisIndex_fin (m + 2) (by omega)
      obtain ⟨e2⟩ := exists_equiv_fesBasisIndex_fin (m + 1) (by omega)
      let splitEquiv : FESBasisIndex (m + 3) ≃
          FESBasisIndex (m + 1) ⊕ FESBasisIndex (m + 2) := {
        toFun := fun ⟨b, hb, hsum⟩ ↦
          match b, hb, hsum with
          | [], _, hsum => absurd hsum (by simp)
          | x :: xs, hb, hsum =>
              if hx1 : x = 1 then
                Sum.inr ⟨xs, fun y hy ↦ hb y (List.mem_cons_of_mem _ hy),
                  by simp only [List.sum_cons] at hsum; omega⟩
              else
                Sum.inl ⟨xs, fun y hy ↦ hb y (List.mem_cons_of_mem _ hy), by
                  have hx := hb x List.mem_cons_self
                  simp only [List.sum_cons] at hsum; omega⟩
        invFun := fun
          | Sum.inl ⟨xs, hxs, hsum⟩ =>
              ⟨2 :: xs, fun y hy ↦ by
                rcases List.mem_cons.mp hy with rfl | hmem
                · exact Or.inr rfl
                · exact hxs y hmem, by simp; omega⟩
          | Sum.inr ⟨xs, hxs, hsum⟩ =>
              ⟨1 :: xs, fun y hy ↦ by
                rcases List.mem_cons.mp hy with rfl | hmem
                · exact Or.inl rfl
                · exact hxs y hmem, by simp [hsum]; omega⟩
        left_inv := fun ⟨b, hb, hsum⟩ ↦ by
          cases b with
          | nil => simp at hsum
          | cons x xs =>
            dsimp only
            split_ifs with hx1
            · subst hx1; rfl
            · have hx := hb x List.mem_cons_self
              rcases hx with rfl | rfl
              · exact absurd rfl hx1
              · rfl
        right_inv := fun s ↦ by
          rcases s with ⟨xs, hxs, hsum⟩ | ⟨xs, hxs, hsum⟩ <;> simp
      }
      have hfib : Nat.fib (m + 1) + Nat.fib (m + 2) = Nat.fib (m + 3) :=
        (Nat.fib_add_two (n := m + 1)).symm
      exact ⟨splitEquiv.trans ((Equiv.sumCongr e2 e1).trans (finSumFinEquiv.trans (finCongr hfib)))⟩

/-- The finite Euler sum $\zeta_{\mathcal{A}}(\bar{1}, b_2, \dots, b_{d+1}) \in \mathcal{A}$
indexed by `FESBasisIndex w`. -/
noncomputable def fesBasisElement (w : ℕ) (idx : FESBasisIndex w) : KanekoZagierRing :=
  finiteEulerSum (.neg 1 :: idx.1.map fun k ↦ if k = 1 then .pos 1 else .pos 2)

/-- **Conjecture 3.11** (`conj:FESbasis`, `main.tex` lines 759--765): for every integer $w \ge 1$,
the family $\{\zeta_{\mathcal{A}}(\bar{1}, b_2, \dots, b_d) : b_j \in \{1, 2\}, 1 + \sum b_j = w\}$
is a $\mathbb{Q}$-basis of $\mathsf{FES}_w$. -/
def FESBasisConjecture : Prop :=
  ∀ w : ℕ, 1 ≤ w →
    LinearIndependent ℚ (fesBasisElement w) ∧
      Submodule.span ℚ (Set.range (fesBasisElement w)) = fesSubspace w

/-- Consequence of Conjecture 3.11: $\dim_{\mathbb{Q}} \mathsf{FES}_w = F_{w-1} = \mathrm{fib}(w)$
for all $w \ge 1$. -/
theorem FESBasisConjecture.finrank_fesSubspace (h : FESBasisConjecture) {w : ℕ} (hw : 1 ≤ w) :
    Module.finrank ℚ (fesSubspace w) = Nat.fib w := by
  obtain ⟨hli, hspan⟩ := h w hw
  obtain ⟨e⟩ := exists_equiv_fesBasisIndex_fin w hw
  let : Fintype (FESBasisIndex w) := Fintype.ofEquiv _ e.symm
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_congr e, Fintype.card_fin]

/-- Enumerates all lists in `{1, 2}^*` summing to `n`, structurally recursing on `fuel`. -/
def oneTwoSumsFuel : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, 0 => [[]]
  | fuel + 1, n + 1 =>
      (oneTwoSumsFuel fuel n).map (1 :: ·) ++
        (if 1 ≤ n then (oneTwoSumsFuel fuel (n - 1)).map (2 :: ·) else [])

private lemma mem_oneTwoSumsFuel_iff :
    ∀ (fuel n : ℕ) (b : List ℕ), n ≤ fuel →
      (b ∈ oneTwoSumsFuel fuel n ↔ (∀ x ∈ b, x = 1 ∨ x = 2) ∧ b.sum = n)
  | 0, 0, b, _ => by
      simp only [oneTwoSumsFuel, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hb, hs⟩
        cases b with
        | nil => rfl
        | cons x _ =>
          have hx := hb x List.mem_cons_self
          simp only [List.sum_cons] at hs
          rcases hx with rfl | rfl <;> omega
  | 0, n + 1, _, h => by omega
  | _ + 1, 0, b, _ => by
      simp only [oneTwoSumsFuel, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hb, hs⟩
        cases b with
        | nil => rfl
        | cons x _ =>
          have hx := hb x List.mem_cons_self
          simp only [List.sum_cons] at hs
          rcases hx with rfl | rfl <;> omega
  | fuel + 1, n + 1, b, hn => by
      dsimp only [oneTwoSumsFuel]
      simp only [List.mem_append, List.mem_map]
      constructor
      · rintro (⟨xs, hxs, rfl⟩ | hright)
        · obtain ⟨hb, hs⟩ := (mem_oneTwoSumsFuel_iff fuel n xs (by omega)).mp hxs
          refine ⟨fun x hx ↦ ?_, by simp [hs]; omega⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inl rfl
          · exact hb x hx'
        · by_cases hn1 : 1 ≤ n
          · simp only [hn1, ↓reduceIte, List.mem_map] at hright
            rcases hright with ⟨xs, hxs, rfl⟩
            obtain ⟨hb, hs⟩ := (mem_oneTwoSumsFuel_iff fuel (n - 1) xs (by omega)).mp hxs
            refine ⟨fun x hx ↦ ?_, by simp [hs]; omega⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact Or.inr rfl
            · exact hb x hx'
          · simp [hn1] at hright
      · rintro ⟨hb, hs⟩
        cases b with
        | nil => simp at hs
        | cons x xs =>
          have hx := hb x List.mem_cons_self
          have hbxs : ∀ y ∈ xs, y = 1 ∨ y = 2 := fun y hy ↦ hb y (List.mem_cons_of_mem _ hy)
          simp only [List.sum_cons] at hs
          rcases hx with rfl | rfl
          · left
            exact ⟨xs, (mem_oneTwoSumsFuel_iff fuel n xs (by omega)).mpr ⟨hbxs, by omega⟩, rfl⟩
          · right
            have hn1 : 1 ≤ n := by omega
            simp only [hn1, ↓reduceIte]
            exact List.mem_map.mpr
              ⟨xs, (mem_oneTwoSumsFuel_iff fuel (n - 1) xs (by omega)).mpr ⟨hbxs, by omega⟩, rfl⟩

/-- Converts a `{1, 2}`-tuple `(b_2, ..., b_d)` to the signed composition
`(.neg 1, pos b_2, ..., pos b_d)`. -/
def fesBasisSignedList (b : List ℕ) : List SignedIndex :=
  .neg 1 :: b.map fun k ↦ if k = 1 then .pos 1 else .pos 2

private lemma weight_fesBasisSignedList :
    ∀ (b : List ℕ), (∀ x ∈ b, x = 1 ∨ x = 2) →
      SignedIndex.weight (fesBasisSignedList b) = 1 + b.sum
  | [], _ => rfl
  | x :: xs, hb => by
      have hx := hb x List.mem_cons_self
      have ih := weight_fesBasisSignedList xs fun y hy ↦ hb y (List.mem_cons_of_mem _ hy)
      dsimp only [fesBasisSignedList] at ih ⊢
      rcases hx with rfl | rfl
      · simp only [List.map_cons, SignedIndex.weight_cons, SignedIndex.neg_abs, PNat.val_ofNat,
          ↓reduceIte, SignedIndex.pos_abs, List.sum_cons] at ih ⊢
        omega
      · simp only [List.map_cons, SignedIndex.weight_cons, SignedIndex.neg_abs, PNat.val_ofNat,
          OfNat.ofNat_ne_one, ↓reduceIte, SignedIndex.pos_abs, List.sum_cons] at ih ⊢
        omega

/-- Checks that Conjecture 3.11's signed lists in weight `w` evaluate to `bVecs`. -/
def checkFesBasisBVecs (sTree : BinTree (List SignedIndex)) (cTree : BinTree (ℕ × ℕ))
    (xTree : BinTree (List ℤ)) (D H N K w : ℕ) (bVecs : List (List ℤ)) : Bool :=
  let ls := (oneTwoSumsFuel w (w - 1)).map fesBasisSignedList
  ls.length == bVecs.length &&
    (ls.zip bVecs).all fun (s, b) ↦ evalIntExprToVec sTree cTree xTree D H N K [(1, s)] == some b

private lemma span_range_fesBasisElement_eq_of_cert {w D H N K : ℕ} {dAll : ℤ}
    (hw1 : 1 ≤ w) (hw6 : w ≤ 6) (C : FESWeightCert w D H N K dAll)
    (bVecs : List (List ℤ)) (witUB : List (ℤ × List ℤ))
    (hb : checkFesBasisBVecs C.sTree C.cTree C.xTree D H N K w bVecs = true)
    (hub : checkIntVecSpanSub K ((List.range K).map (unitVecZ K)) bVecs witUB = true) :
    Submodule.span ℚ (Set.range (fesBasisElement w)) = fesSubspace w := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨idx, rfl⟩
    refine Submodule.subset_span ⟨.neg 1 :: idx.1.map (fun k ↦ if k = 1 then .pos 1 else .pos 2),
      ?_, rfl⟩
    have hwt := weight_fesBasisSignedList idx.1 idx.2.1
    rw [idx.2.2] at hwt
    exact hwt
  · rw [fesSubspace_eq_span_fesGens_of_cert hw1 hw6 C]
    dsimp only [checkFesBasisBVecs] at hb
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hb
    rcases hb with ⟨hlen, hall⟩
    rw [List.length_map] at hlen
    have hb_each : ∀ i (hi : i < (oneTwoSumsFuel w (w - 1)).length),
        ∃ (_ : i < bVecs.length),
          (bVecs[i]'(hlen ▸ hi)).length = K ∧
            intVecEval (fesGens w) (bVecs[i]'(hlen ▸ hi)) ∈
              Submodule.span ℚ (Set.range (fesBasisElement w)) := by
      intro i hi
      have hi' : i < bVecs.length := hlen ▸ hi
      refine ⟨hi', ?_⟩
      have hmem :
          (((oneTwoSumsFuel w (w - 1)).map fesBasisSignedList)[i]'(by simp [hi]),
            bVecs[i]) ∈
            ((oneTwoSumsFuel w (w - 1)).map fesBasisSignedList).zip bVecs := by
        rw [List.mem_iff_getElem]
        refine ⟨i, by simp [hi, hi'], by simp [List.getElem_zip]⟩
      have hev := evalIntExprToVec_sound C
        [(1, ((oneTwoSumsFuel w (w - 1)).map fesBasisSignedList)[i]'(by simp [hi]))]
        (hall _ hmem)
      dsimp only at hev
      refine ⟨hev.1, ?_⟩
      rw [← hev.2, intExprEval_cons, intExprEval_nil, add_zero, Int.cast_one, one_smul]
      have hmem_oneTwo : (oneTwoSumsFuel w (w - 1))[i] ∈ oneTwoSumsFuel w (w - 1) :=
        List.getElem_mem hi
      obtain ⟨h12, hsum⟩ :=
        (mem_oneTwoSumsFuel_iff w (w - 1) _ (by omega)).mp hmem_oneTwo
      let idx : FESBasisIndex w := ⟨(oneTwoSumsFuel w (w - 1))[i], h12, by omega⟩
      have hfb : finiteEulerSum (((oneTwoSumsFuel w (w - 1)).map fesBasisSignedList)[i]'
            (by simp [hi])) =
          fesBasisElement w idx := by
        simp [fesBasisElement, fesBasisSignedList, idx]
      rw [hfb]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
    have hb_len : ∀ b ∈ bVecs, b.length = K := by
      intro b hbmem
      rw [List.mem_iff_getElem] at hbmem
      obtain ⟨i, hi', rfl⟩ := hbmem
      exact (hb_each i (hlen.symm ▸ hi')).2.1
    have hunit_eq : ((List.range K).map (unitVecZ K)).map (intVecEval (fesGens w)) = fesGens w := by
      refine List.ext_getElem (by simp [C.hK]) fun k hk1 hk2 ↦ ?_
      have hk_lt : k < K := by simpa using hk1
      simp only [List.getElem_map, List.getElem_range]
      have hu := intVecEval_unit (fesGens w) (C.hK.symm ▸ hk_lt) 1
      simpa [unitVecZ_def, C.hK] using hu
    have hspan_sub := span_le_of_checkIntVecSpanSub (fesGens w) K C.hK hb_len hub
    rw [hunit_eq] at hspan_sub
    refine hspan_sub.trans (Submodule.span_le.mpr fun x hx ↦ ?_)
    rw [Set.mem_ofPred_eq, List.mem_map] at hx
    rcases hx with ⟨b, hbmem, rfl⟩
    rw [List.mem_iff_getElem] at hbmem
    obtain ⟨i, hi', rfl⟩ := hbmem
    exact (hb_each i (hlen.symm ▸ hi')).2.2

/-- **Low-weight Conjecture 3.11 generation** (`main.tex` line 777): Theorem 3.10 implies that the
Fibonacci family $\{\zeta_{\mathcal{A}}(\bar{1}, b_2, \dots, b_d) : b_j \in \{1, 2\},
1 + \sum b_j = w\}$ spans $\mathsf{FES}_w$ for all $1 \le w \le 6$. -/
theorem span_range_fesBasisElement_eq_fesSubspace (w : ℕ) (hw1 : 1 ≤ w) (hw6 : w ≤ 6) :
    Submodule.span ℚ (Set.range (fesBasisElement w)) = fesSubspace w := by
  have hw : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by omega
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact span_range_fesBasisElement_eq_of_cert (by decide) (by decide) fesCertOne
      fesBasisBVecs1 fesBasisWitUB1 (by decide) (by decide)
  · exact span_range_fesBasisElement_eq_of_cert (by decide) (by decide) fesCertTwo
      fesBasisBVecs2 fesBasisWitUB2 (by decide) (by decide)
  · exact span_range_fesBasisElement_eq_of_cert (by decide) (by decide) fesCertThree
      fesBasisBVecs3 fesBasisWitUB3 (by decide) (by decide)
  · exact span_range_fesBasisElement_eq_of_cert (by decide) (by decide) fesCertFour
      fesBasisBVecs4 fesBasisWitUB4 (by decide) (by decide)
  · exact span_range_fesBasisElement_eq_of_cert (by decide) (by decide) fesCertFive
      fesBasisBVecs5 fesBasisWitUB5 (by decide) (by decide)
  · exact span_range_fesBasisElement_eq_of_cert (by decide) (by decide) fesCertSix
      fesBasisBVecs6 fesBasisWitUB6 (by decide) (by decide)

/-- Assuming Conjecture 3.11 (`FESBasisConjecture`), the five weight-$5$ generators `fesGens 5`
are $\mathbb{Q}$-linearly independent in $\mathcal{A}$. -/
theorem linearIndependent_fesGens_five_of_conjecture (hconj : FESBasisConjecture) :
    LinearIndependent ℚ (fun i : Fin 5 ↦ (fesGens 5)[i]) := by
  have hdim := hconj.finrank_fesSubspace (by decide : 1 ≤ 5)
  rw [show Nat.fib 5 = 5 from rfl] at hdim
  have hmem : ∀ i : Fin 5, (fesGens 5)[i] ∈ fesSubspace 5 := fun i ↦
    fesGens_subset_fesSubspace (by decide) (by decide) _ (List.getElem_mem _)
  let b : Fin 5 → fesSubspace 5 := fun i ↦ ⟨(fesGens 5)[i], hmem i⟩
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range b) := by
    intro x _
    have hx : (x : KanekoZagierRing) ∈
        Submodule.span ℚ ({y | y ∈ fesGens 5} : Set KanekoZagierRing) := by
      rw [← fesSubspace_eq_span_fesGens_of_cert (by decide) (by decide) fesCertFive]
      exact x.2
    have hsub : Submodule.span ℚ ({y | y ∈ fesGens 5} : Set KanekoZagierRing) ≤
        Submodule.map (fesSubspace 5).subtype (Submodule.span ℚ (Set.range b)) := by
      refine Submodule.span_le.mpr fun y hy ↦ ?_
      rw [Set.mem_ofPred_eq, List.mem_iff_getElem] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      have hi5 : i < 5 := by simpa [fesGens_def] using hi
      exact Submodule.mem_map.mpr ⟨b ⟨i, hi5⟩, Submodule.subset_span ⟨⟨i, hi5⟩, rfl⟩, rfl⟩
    rcases Submodule.mem_map.mp (hsub hx) with ⟨y, hy, hyx⟩
    have hy_eq : y = x := Subtype.ext hyx
    rwa [← hy_eq]
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by simp [hdim])
  exact (LinearMap.linearIndependent_iff (fesSubspace 5).subtype
    (Submodule.ker_subtype (fesSubspace 5))).mpr hli

private lemma sum_fin5_fesGens (g : Fin 5 → ℚ) :
    (∑ i : Fin 5, g i • (fesGens 5)[i]) =
      g 0 • fermatQuotientTwo ^ 5 +
      g 1 • (fermatQuotientTwo ^ 2 * bernoulliKanekoZagier 3) +
      g 2 • bernoulliKanekoZagier 5 +
      g 3 • finiteEulerSum [.neg 1, .pos 2, .pos 2] +
      g 4 • finiteEulerSum [.neg 1, .neg 2, .pos 2] := by
  rw [Fin.sum_univ_five]
  simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
    fesGens_def, List.getElem_cons_succ, List.getElem_cons_zero]

/-- Conditional disproof under Conjecture 3.11 (`FESBasisConjecture`) showing that the literal
displayed formula for $T_{\mathcal{A}}(1, 2, 2)$ in `main.tex` line 801 fails in $\mathcal{A}$.
-/
theorem finiteMultipleT_one_two_two_literal_false_of_conjecture (hconj : FESBasisConjecture) :
    finiteMultipleT [1, 2, 2] ≠
      (-1605 / 256 : ℚ) • bernoulliKanekoZagier 5 +
        (9 / 2 : ℚ) • (fermatQuotientTwo ^ 2 * bernoulliKanekoZagier 3) +
        (3 : ℚ) • finiteEulerSum [.neg 1, .pos 1, .pos 1, .pos 2] := by
  intro heq
  rw [finiteMultipleT_one_two_two_repaired, finiteEulerSum_neg_one_one_one_two] at heq
  let g : Fin 5 → ℚ := ![0, 9 / 8, 0, -1, 0]
  have hsum0 : ∑ i : Fin 5, g i • (fesGens 5)[i] = 0 := by
    rw [sum_fin5_fesGens g]
    have hg0 : g 0 = 0 := rfl
    have hg1 : g 1 = 9 / 8 := rfl
    have hg2 : g 2 = 0 := rfl
    have hg3 : g 3 = -1 := rfl
    have hg4 : g 4 = 0 := rfl
    rw [hg0, hg1, hg2, hg3, hg4, ← sub_eq_zero.mpr heq.symm]
    module
  have hc := Fintype.linearIndependent_iff.mp
    (linearIndependent_fesGens_five_of_conjecture hconj) g hsum0 1
  have hg1 : g 1 = 9 / 8 := rfl
  rw [hg1] at hc
  norm_num at hc

/-- Conditional proof under Conjecture 3.11 (`FESBasisConjecture`) that
$\zeta_{\mathcal{A}}(\bar{1}, 1, 1, 2) \notin \mathsf{FMTV}_5$. -/
theorem finiteEulerSum_neg_one_one_one_two_not_mem_fmtvSubspace_of_conjecture
    (hconj : FESBasisConjecture) :
    finiteEulerSum [.neg 1, .pos 1, .pos 1, .pos 2] ∉ fmtvSubspace 5 := by
  intro hmem
  rw [fmtvSubspace_five_eq_span, Submodule.mem_span_insert] at hmem
  rcases hmem with ⟨a, y, hy, ha⟩
  rw [Submodule.mem_span_insert] at hy
  rcases hy with ⟨b, z, hz, hb⟩
  rw [Submodule.mem_span_singleton] at hz
  rcases hz with ⟨c, rfl⟩
  rw [hb, finiteEulerSum_neg_one_one_one_two] at ha
  let g : Fin 5 → ℚ := ![0, -9 / 8, 125 / 64 - a, -3 / 8 - b, -1 / 8 - c]
  have hsum0 : ∑ i : Fin 5, g i • (fesGens 5)[i] = 0 := by
    rw [sum_fin5_fesGens g]
    have hg0 : g 0 = 0 := rfl
    have hg1 : g 1 = -9 / 8 := rfl
    have hg2 : g 2 = 125 / 64 - a := rfl
    have hg3 : g 3 = -3 / 8 - b := rfl
    have hg4 : g 4 = -1 / 8 - c := rfl
    rw [hg0, hg1, hg2, hg3, hg4, ← sub_eq_zero.mpr ha]
    module
  have hc := Fintype.linearIndependent_iff.mp
    (linearIndependent_fesGens_five_of_conjecture hconj) g hsum0 1
  have hg1 : g 1 = -9 / 8 := rfl
  rw [hg1] at hc
  norm_num at hc

/-- Conditional disproof under Conjecture 3.11 (`FESBasisConjecture`) showing that the literal
weight-$5$ generating set in Theorem 3.13 (`main.tex` line 813) differs from $\mathsf{FMTV}_5$. -/
theorem fmtvSubspace_five_literal_false_of_conjecture (hconj : FESBasisConjecture) :
    fmtvSubspace 5 ≠
      Submodule.span ℚ ({bernoulliKanekoZagier 5, finiteEulerSum [.neg 1, .pos 2, .pos 2],
        finiteEulerSum [.neg 1, .pos 1, .pos 1, .pos 2]} : Set KanekoZagierRing) := by
  intro heq
  apply finiteEulerSum_neg_one_one_one_two_not_mem_fmtvSubspace_of_conjecture hconj
  rw [heq]
  exact Submodule.subset_span (by simp)

/-- Indexing set for Zlobin's conjectured basis of $\mathsf{ES}_w$ (Conjecture 3.12): nonempty
tuples $(b_1, \dots, b_d) \in \{1, 2\}^d$ ($d \ge 1$) with $\sum b_j = w$. -/
def ZlobinBasisIndex (w : ℕ) : Type :=
  {b : List ℕ // b ≠ [] ∧ (∀ x ∈ b, x = 1 ∨ x = 2) ∧ b.sum = w}

/-- Bijection $\mathrm{ZlobinBasisIndex}(w) \simeq \mathrm{Fin}(F_w)$ where
$F_w = \mathrm{Nat.fib}(w + 1)$ for all $w \ge 1$. -/
theorem exists_equiv_zlobinBasisIndex_fin (w : ℕ) (hw : 1 ≤ w) :
    Nonempty (ZlobinBasisIndex w ≃ Fin (Nat.fib (w + 1))) := by
  obtain ⟨e⟩ := exists_equiv_fesBasisIndex_fin (w + 1) (by omega)
  let equivFES : ZlobinBasisIndex w ≃ FESBasisIndex (w + 1) := {
    toFun := fun ⟨b, _, hb, hsum⟩ ↦ ⟨b, hb, by omega⟩
    invFun := fun ⟨b, hb, hsum⟩ ↦
      ⟨b, fun hnil ↦ by subst hnil; simp at hsum; omega, hb, by omega⟩
    left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
    right_inv := fun ⟨_, _, _⟩ ↦ rfl
  }
  exact ⟨equivFES.trans e⟩

/-- The ordinary Euler sum $\zeta(\overline{b_1}, b_2, \dots, b_d) \in \mathbb{R}$ indexed by
`ZlobinBasisIndex w`. -/
noncomputable def zlobinBasisElement (w : ℕ) (idx : ZlobinBasisIndex w) : ℝ :=
  eulerSum (match idx.1 with
    | [] => []
    | b₁ :: rest =>
        (if b₁ = 1 then .neg 1 else .neg 2) ::
          rest.map fun k ↦ if k = 1 then .pos 1 else .pos 2)

/-- **Conjecture 3.12** (`conj:Zlobin`, `main.tex` lines 769--775): for every integer $w \ge 1$,
the family $\{\zeta(\overline{b_1}, b_2, \dots, b_d) : d \ge 1, b_j \in \{1, 2\}, \sum b_j = w\}$
is a $\mathbb{Q}$-basis of $\mathsf{ES}_w$. -/
def ZlobinEulerSumBasisConjecture : Prop :=
  ∀ w : ℕ, 1 ≤ w →
    LinearIndependent ℚ (zlobinBasisElement w) ∧
      Submodule.span ℚ (Set.range (zlobinBasisElement w)) = esSubspace w

/-- Consequence of Conjecture 3.12: $\dim_{\mathbb{Q}} \mathsf{ES}_w = F_w = \mathrm{fib}(w + 1)$
for all $w \ge 1$. -/
theorem ZlobinEulerSumBasisConjecture.finrank_esSubspace
    (h : ZlobinEulerSumBasisConjecture) {w : ℕ} (hw : 1 ≤ w) :
    Module.finrank ℚ (esSubspace w) = Nat.fib (w + 1) := by
  obtain ⟨hli, hspan⟩ := h w hw
  obtain ⟨e⟩ := exists_equiv_zlobinBasisIndex_fin w hw
  let : Fintype (ZlobinBasisIndex w) := Fintype.ofEquiv _ e.symm
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_congr e, Fintype.card_fin]

/-- **Conjecture 3.18** (`conj:T1_w`, `main.tex` lines 905--910): for every odd $w \ge 3$,
$$T_{\mathcal{A}}(\{1\}^w) = -S_{\mathcal{A}}(\{1\}^w) = \frac{2^{w-1}-1}{2^{2w-2}}\,\beta_w,
\qquad
T_{\shuffle}^{\mathcal{S}}(\{1\}^w) = -S_{\shuffle}^{\mathcal{S}}(\{1\}^w)
  = \frac{2^{w-1}-1}{2^{2w-2}}\,\zeta(w).$$ -/
def OddWeightUnitFMTVConjecture : Prop :=
  ∀ w : ℕ, 3 ≤ w → Odd w →
    finiteMultipleT (List.replicate w 1) = -finiteMultipleS (List.replicate w 1) ∧
    finiteMultipleT (List.replicate w 1) =
      (((2 : ℚ) ^ (w - 1) - 1) / (2 : ℚ) ^ (2 * w - 2)) • bernoulliKanekoZagier w ∧
    symmetricMultipleT .shuffle (List.replicate w 1) =
      -symmetricMultipleS .shuffle (List.replicate w 1) ∧
    symmetricMultipleT .shuffle (List.replicate w 1) =
      (((2 : ℝ) ^ (w - 1) - 1) / (2 : ℝ) ^ (2 * w - 2)) * (riemannZeta (w : ℂ)).re

/-- **Conjecture 3.19** (`conj:S1_w`, `main.tex` lines 919--927): for every even $w \ge 2$, there
exist rational numbers $c_1, \dots, c_{w/2} \in \mathbb{Q}$ such that
$$S_{\mathcal{A}}(\{1\}^w) = \sum_{j=1}^{w/2} c_j\,S_{\mathcal{A}}(j, w - j),
\qquad
S_{\shuffle}^{\mathcal{S}}(\{1\}^w) = \sum_{j=1}^{w/2} c_j\,S_{\shuffle}^{\mathcal{S}}(j, w - j),$$
and $\{S_{\mathcal{A}}(j, w - j)\}_{1 \le j \le w/2}$ and
$\{S_{\shuffle}^{\mathcal{S}}(j, w - j)\}_{1 \le j \le w/2}$ are each $\mathbb{Q}$-linearly
independent. -/
def EvenWeightUnitFMSVConjecture : Prop :=
  ∀ w : ℕ, 2 ≤ w → Even w →
    (∃ c : Fin (w / 2) → ℚ,
      finiteMultipleS (List.replicate w 1) =
        ∑ j : Fin (w / 2), c j • finiteMultipleS [j.1 + 1, w - (j.1 + 1)] ∧
      symmetricMultipleS .shuffle (List.replicate w 1) =
        ∑ j : Fin (w / 2), (c j : ℝ) *
          symmetricMultipleS .shuffle [⟨j.1 + 1, Nat.succ_pos _⟩, ⟨w - (j.1 + 1), by omega⟩]) ∧
    LinearIndependent ℚ
      (fun j : Fin (w / 2) ↦ finiteMultipleS [j.1 + 1, w - (j.1 + 1)]) ∧
    LinearIndependent ℚ
      (fun j : Fin (w / 2) ↦
        symmetricMultipleS .shuffle [⟨j.1 + 1, Nat.succ_pos _⟩, ⟨w - (j.1 + 1), by omega⟩])

/-- **Conjecture-Principle-Philosophy 5.1** (`cpp`, `main.tex` lines 1081--1092) for finite Euler
sums and finite alternating multiple $T$-values in $\mathcal{A}$:
1. Same-weight $\mathbb{Q}$-linear independence implies $\mathbb{Q}$-algebraic independence.
2. Nonzero elements of pairwise distinct positive weights are $\mathbb{Q}$-linearly independent.
3. Any single nonzero element of positive weight is transcendental over $\mathbb{Q}$. -/
def ConjecturePrinciplePhilosophy : Prop :=
  (∀ (w : ℕ) (ι : Type) (f : ι → KanekoZagierRing),
    1 ≤ w → (∀ i, f i ∈ fesSubspace w ∨ f i ∈ famtvSubspace w) →
    LinearIndependent ℚ f → AlgebraicIndependent ℚ f) ∧
  (∀ (ι : Type) (wt : ι → ℕ) (f : ι → KanekoZagierRing),
    (∀ i, 1 ≤ wt i ∧ (f i ∈ fesSubspace (wt i) ∨ f i ∈ famtvSubspace (wt i)) ∧ f i ≠ 0) →
    Function.Injective wt → LinearIndependent ℚ f) ∧
  (∀ (w : ℕ) (x : KanekoZagierRing),
    1 ≤ w → (x ∈ fesSubspace w ∨ x ∈ famtvSubspace w) → x ≠ 0 → Transcendental ℚ x)

/-- **Conjecture 5.2** (`conj:dimFMTVs`, `main.tex` lines 1123--1128): for all $k \ge 1$,
$$\dim_{\mathbb{Q}} \mathsf{FMTV}_{2k+1} = \dim_{\mathbb{Q}} \mathsf{FMTV}_{2k}
  + \dim_{\mathbb{Q}} \mathsf{FMTV}_{2k-1}.$$ -/
def DimFMTVConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Module.finrank ℚ (fmtvSubspace (2 * k + 1)) =
      Module.finrank ℚ (fmtvSubspace (2 * k)) + Module.finrank ℚ (fmtvSubspace (2 * k - 1))

private lemma allSignedLists_length_aux :
    ∀ (n w : ℕ), 1 ≤ w → w ≤ n → (allSignedLists w).length = 2 * 3 ^ (w - 1)
  | 0, _, hw1, hwn => by omega
  | n + 1, 0, hw1, _ => by omega
  | n + 1, 1, _, _ => by simp [allSignedLists]
  | n + 1, m + 2, _, hwn => by
      have hsucc : (allSignedLists (m + 2)).length =
          2 * (allSignedLists (m + 1)).length + (allSignedLists (m + 1)).length := by
        rw [allSignedLists_def]; dsimp only
        rw [List.length_flatMap, List.range_succ_eq_map, List.map_cons, List.map_map,
          List.sum_cons]
        simp only [Nat.sub_zero, List.length_append, List.length_map, ← two_mul]
        congr 1
        rw [allSignedLists_def]; dsimp only
        rw [List.length_flatMap]
        congr 1
        refine List.map_congr_left fun i _ ↦ ?_
        simp only [Function.comp_apply, List.length_append, List.length_map, ← two_mul]
        congr 3; omega
      have ih := allSignedLists_length_aux n (m + 1) (by omega) (by omega)
      rw [hsucc, ih, show m + 2 - 1 = (m + 1 - 1) + 1 by omega, pow_succ']
      ring

/-- Exact count of signed compositions of weight $w \ge 1$: $|\mathbb{D}^w_{\mathrm{wt}=w}| =
2 \cdot 3^{w-1}$. -/
theorem allSignedLists_length {w : ℕ} (hw : 1 ≤ w) :
    (allSignedLists w).length = 2 * 3 ^ (w - 1) :=
  allSignedLists_length_aux w w hw le_rfl

/-- General dimension upper bound $\dim_{\mathbb{Q}} \mathsf{FAMTV}_w \le 2 \cdot 3^{w-1}$
for all $w \ge 1$, obtained by spanning $\mathsf{FAMTV}_w$ by all signed compositions of
weight $w$. -/
theorem finrank_famtvSubspace_le (w : ℕ) (hw : 1 ≤ w) :
    Module.finrank ℚ (famtvSubspace w) ≤ 2 * 3 ^ (w - 1) := by
  classical
  have hsub : famtvSubspace w ≤
      Submodule.span ℚ (((allSignedLists w).toFinset.image finiteAltMultipleT :
        Finset KanekoZagierRing) : Set KanekoZagierRing) := by
    refine Submodule.span_le.mpr fun x ⟨s, hs, hx⟩ ↦ Submodule.subset_span ?_
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨s, List.mem_toFinset.mpr (mem_allSignedLists_of_weight hs), hx⟩
  calc Module.finrank ℚ (famtvSubspace w)
      ≤ Module.finrank ℚ (Submodule.span ℚ (((allSignedLists w).toFinset.image finiteAltMultipleT :
          Finset KanekoZagierRing) : Set KanekoZagierRing)) := Submodule.finrank_mono hsub
    _ ≤ ((allSignedLists w).toFinset.image finiteAltMultipleT).card := finrank_span_finset_le_card _
    _ ≤ (allSignedLists w).toFinset.card := Finset.card_image_le
    _ ≤ (allSignedLists w).length := List.toFinset_card_le _
    _ = 2 * 3 ^ (w - 1) := allSignedLists_length hw

end ConjecturesAndDimensions

end Papers.arxiv_2403_18075
