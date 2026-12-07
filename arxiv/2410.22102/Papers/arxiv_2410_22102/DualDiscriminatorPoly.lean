module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpitha P. Bharathi, Monaldo Mastrolilli,
   "Ideal Membership Problem for Boolean Minority and Dual Discriminator", arXiv:2410.22102,
   https://arxiv.org/abs/2410.22102, DOI: https://doi.org/10.1137/23m1556010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22102.DualDiscriminatorCPC
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Dual Discriminator: Lemma 4.3 (`lem:GB of I_CPC_i`), Polytime Algorithm 3, and Extension Lemma

This module proves Lemma 4.3 (`lem_GB_of_I_CPC`: polynomial-time computation of a `degLex`
Gröbner basis of the chained permutation constraint ideal `I_{CPC_i}`), deterministic multi-tape
polynomial-time computability of Algorithm 3 (`polytime_dualDiscRawGB`), the finite-subset partial
solution extension lemma for dual-discriminator instances (`exists_solution_extending_finset`), and
univariate/multivariate vanishing on Cartesian products (`eq_zero_of_eval_product_zero`).

## Main results

* `Papers.arxiv_2410_22102.lem_GB_of_I_CPC`: Lemma 4.3 (`main.tex:895–897`).
* `Papers.arxiv_2410_22102.polytime_unaryLe`,
  `Papers.arxiv_2410_22102.polytime_unaryLt`, and
  `Papers.arxiv_2410_22102.polytime_dualDiscRawGB`: unary comparison primitives and
  polynomial-time Turing machine certificate for Algorithm 3.
* `Papers.arxiv_2410_22102.exists_solution_extending_finset`: solution extension for pairwise
  consistent assignments in dual-discriminator CSPs.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial PaperLib PaperLib.MonomialOrder PaperLib.Polymorphism
open Cslib.Complexity Turing.MultiTapeTM

section DualDiscPolyAndCPC

/-- Poly-time singleton list constructor `x ↦ [x]`. -/
theorem polytime_listSingleton {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun x : α ↦ [x]) enc (encList enc) :=
  ((ComputableInPolyTime.cons enc).comp
    (ComputableInPolyTime.id'.prod
      (ComputableInPolyTime.const (encOut := encList enc) []))).of_enc_eq fun _ ↦ rfl

/-- Poly-time unary `BEq` `(a, b) ↦ (a == b)`. -/
theorem polytime_unaryEq :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 == p.2) (encPair encUnary encUnary) encBool :=
  ((ComputableInPolyTime.fst encUnary encUnary).beq
    (ComputableInPolyTime.snd encUnary encUnary)).of_enc_eq fun _ ↦ rfl

/-- Poly-time unary `≤` `(a, b) ↦ decide (a ≤ b)`. -/
theorem polytime_unaryLe :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.1 ≤ p.2))
      (encPair encUnary encUnary) encBool :=
  ComputableInPolyTime.unary_le'
    (ComputableInPolyTime.fst encUnary encUnary) (ComputableInPolyTime.snd encUnary encUnary)

/-- Poly-time unary `<` `(a, b) ↦ decide (a < b)`. -/
theorem polytime_unaryLt :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.1 < p.2))
      (encPair encUnary encUnary) encBool :=
  ComputableInPolyTime.unary_lt'
    (ComputableInPolyTime.fst encUnary encUnary) (ComputableInPolyTime.snd encUnary encUnary)

/-- Poly-time rational negation `q ↦ -q`. -/
theorem polytime_ratNeg : ComputableInPolyTime (fun q : ℚ ↦ -q) encRat encRat :=
  (ComputableInPolyTime.rat_sub.comp
    ((ComputableInPolyTime.const (encOut := encRat) (0 : ℚ)).prod
      ComputableInPolyTime.id')).of_enc_eq fun q ↦ congrArg encRat (zero_sub q).symm

/-- Poly-time rational division `(a, b) ↦ a / b`. -/
theorem polytime_ratDiv :
    ComputableInPolyTime (fun p : ℚ × ℚ ↦ p.1 / p.2) (encPair encRat encRat) encRat :=
  (ComputableInPolyTime.rat_mul.comp
    ((ComputableInPolyTime.fst encRat encRat).prod
      (ComputableInPolyTime.rat_inv' (ComputableInPolyTime.snd encRat encRat)))).of_enc_eq
    fun ⟨a, b⟩ ↦ congrArg encRat (div_eq_mul_inv a b).symm

/-- Polynomial-time computability of `netDomIndices`. -/
theorem polytime_netDomIndices (m : ℕ) :
    ComputableInPolyTime (fun r : (ℕ × RawNet) × ℕ ↦ netDomIndices r.1.1 m r.1.2 r.2)
      (encPair (encPair encUnary encRawNet) encUnary) (encList encUnary) := by
  let encA := encPair (encPair encUnary encRawNet) encUnary
  have hf := ComputableInPolyTime.fst encA encUnary
  have hs := ComputableInPolyTime.snd encA encUnary
  have hp : ComputableInPolyTime (fun x : ((ℕ × RawNet) × ℕ) × ℕ ↦
      netDomEntry x.1.1.1 m x.1.1.2 x.1.2 x.2) (encPair encA encUnary) encBool :=
    (polytime_netEntry m).comp (hf.fst'.prod ((hf.snd'.prod hf.snd').prod (hs.prod hs)))
  exact ComputableInPolyTime.filterWith hp ComputableInPolyTime.id'
    (ComputableInPolyTime.const (encOut := encList encUnary) (List.range m))

private theorem polytime_netIsPerm (m : ℕ) :
    let encA := encPair (encPair encUnary encRawNet) (encPair encUnary encUnary)
    ComputableInPolyTime (fun r : (ℕ × RawNet) × (ℕ × ℕ) ↦
      netIsPerm r.1.1 m r.1.2 r.2.1 r.2.2) encA encBool := by
  intro encA
  let encNN := encPair encUnary encRawNet
  let encPQ := encPair encUnary encUnary
  have h1 := ComputableInPolyTime.fst encNN encPQ
  have h2 := ComputableInPolyTime.snd encNN encPQ
  have hsp := (polytime_netDomIndices m).comp (h1.prod h2.fst')
  have hsq := (polytime_netDomIndices m).comp (h1.prod h2.snd')
  have hne := ComputableInPolyTime.bool_not.comp
    ((ComputableInPolyTime.listIsEmpty' encUnary).comp hsp)
  let encB := encPair encA encUnary
  have hrow_pred : ComputableInPolyTime (fun x : ((ℕ × RawNet) × (ℕ × ℕ)) × ℕ ↦
      ((List.range m).filter fun b ↦
        netEntry x.1.1.1 m x.1.1.2 x.1.2.1 x.1.2.2 x.2 b).length == 1)
      encB encBool := by
    have yf := ComputableInPolyTime.fst encB encUnary
    have ys := ComputableInPolyTime.snd encB encUnary
    have hflt := ComputableInPolyTime.filterWith
      ((polytime_netEntry m).comp
        (yf.fst'.fst'.prod (yf.fst'.snd'.prod (yf.snd'.prod ys))))
      ComputableInPolyTime.id'
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range m))
    exact polytime_unaryEq.comp
      (((ComputableInPolyTime.length_list encUnary).comp hflt).prod
        (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hcol_pred : ComputableInPolyTime (fun x : ((ℕ × RawNet) × (ℕ × ℕ)) × ℕ ↦
      ((List.range m).filter fun a ↦
        netEntry x.1.1.1 m x.1.1.2 x.1.2.1 x.1.2.2 a x.2).length == 1)
      encB encBool := by
    have yf := ComputableInPolyTime.fst encB encUnary
    have ys := ComputableInPolyTime.snd encB encUnary
    have hflt := ComputableInPolyTime.filterWith
      ((polytime_netEntry m).comp
        (yf.fst'.fst'.prod (yf.fst'.snd'.prod (ys.prod yf.snd'))))
      ComputableInPolyTime.id'
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range m))
    exact polytime_unaryEq.comp
      (((ComputableInPolyTime.length_list encUnary).comp hflt).prod
        (ComputableInPolyTime.const (encOut := encUnary) 1))
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hne
    (ComputableInPolyTime.allWith hrow_pred ComputableInPolyTime.id' hsp))
    (ComputableInPolyTime.allWith hcol_pred ComputableInPolyTime.id' hsq)

private theorem polytime_netIsIdentity (m : ℕ) :
    let encA := encPair (encPair encUnary encRawNet) (encPair encUnary encUnary)
    ComputableInPolyTime (fun r : (ℕ × RawNet) × (ℕ × ℕ) ↦
      netIsIdentity r.1.1 m r.1.2 r.2.1 r.2.2) encA encBool := by
  intro encA
  let encP := encPair encUnary encUnary
  let pairsM : List (ℕ × ℕ) :=
    (List.range m).flatMap fun a ↦ (List.range m).map fun b ↦ (a, b)
  have hcell : ComputableInPolyTime (fun x : ((ℕ × RawNet) × (ℕ × ℕ)) × (ℕ × ℕ) ↦
      netEntry x.1.1.1 m x.1.1.2 x.1.2.1 x.1.2.2 x.2.1 x.2.2 ==
        (if x.2.1 = x.2.2 then netDomEntry x.1.1.1 m x.1.1.2 x.1.2.1 x.2.1 else false))
      (encPair encA encP) encBool := by
    have xf := ComputableInPolyTime.fst encA encP
    have xs := ComputableInPolyTime.snd encA encP
    have he := (polytime_netEntry m).comp (xf.fst'.prod (xf.snd'.prod xs))
    have hd := (polytime_netEntry m).comp
      (xf.fst'.prod ((xf.snd'.fst'.prod xf.snd'.fst').prod (xs.fst'.prod xs.fst')))
    have heq := polytime_unaryEq.comp xs
    have hrhs := ComputableInPolyTime.ite heq hd
      (ComputableInPolyTime.const (encOut := encBool) false)
    exact (he.beq hrhs).of_enc_eq fun x ↦ congrArg encBool (by
      dsimp only [Function.comp_apply]
      by_cases h : x.2.1 = x.2.2 <;> simp [h, netDomEntry_eq_netEntry])
  refine (ComputableInPolyTime.allWith hcell ComputableInPolyTime.id'
    (ComputableInPolyTime.const (encOut := encList encP) pairsM)).of_enc_eq
      fun r ↦ congrArg encBool ?_
  simp [netIsIdentity_eq_all, pairsM, List.all_flatMap, List.all_map, Function.comp_def]

private theorem polytime_equivClasses {α : Type} {encA : α ↪ List Bool}
    {actFn : α → List ℕ} {rel : α → ℕ → ℕ → Bool}
    (hact : ComputableInPolyTime actFn encA (encList encUnary))
    (hact_bound : ∃ C k, ∀ x, (actFn x).length ≤ C * ((encA x).length + 1) ^ k ∧
      ∀ p ∈ actFn x, p ≤ C * ((encA x).length + 1) ^ k)
    (hrel : ComputableInPolyTime (fun y : (α × ℕ) × ℕ ↦ rel y.1.1 y.1.2 y.2)
      (encPair (encPair encA encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun x ↦ (actFn x).foldl
      (fun cls p ↦ if cls.any (fun c ↦ p ∈ c) then cls
        else cls ++ [(actFn x).filter (rel x p)]) [])
      encA (encList (encList encUnary)) := by
  let encLU := encList encUnary
  let encLLU := encList encLU
  let encSt := encPair encA encLLU
  let encSU := encPair encSt encUnary
  let encZ := encPair encSU encLU
  have wf := ComputableInPolyTime.fst encZ encUnary
  have ws := ComputableInPolyTime.snd encZ encUnary
  have hmem_c : ComputableInPolyTime (fun z : ((α × List (List ℕ)) × ℕ) × List ℕ ↦
      decide (z.1.2 ∈ z.2)) encZ encBool :=
    (ComputableInPolyTime.anyWith
      (polytime_unaryEq.comp (wf.fst'.snd'.prod ws))
      ComputableInPolyTime.id' (ComputableInPolyTime.snd encSU encLU)).of_enc_eq
      fun ⟨⟨_, p⟩, ls⟩ ↦ congrArg encBool (by
        change decide (p ∈ ls) = (ls.any fun y ↦ p == y)
        induction ls with
        | nil => rfl
        | cons a as ih =>
          rw [List.any_cons, ← ih]
          by_cases h1 : p = a <;> by_cases h2 : p ∈ as <;> simp [h1, h2])
  have yf := ComputableInPolyTime.fst encSt encUnary
  have ys := ComputableInPolyTime.snd encSt encUnary
  have hany : ComputableInPolyTime (fun y : (α × List (List ℕ)) × ℕ ↦
      y.1.2.any fun c ↦ decide (y.2 ∈ c)) encSU encBool :=
    ComputableInPolyTime.anyWith hmem_c ComputableInPolyTime.id' yf.snd'
  have tf := ComputableInPolyTime.fst encSU encUnary
  have ts := ComputableInPolyTime.snd encSU encUnary
  have hnew : ComputableInPolyTime (fun y : (α × List (List ℕ)) × ℕ ↦
      (actFn y.1.1).filter (rel y.1.1 y.2)) encSU encLU :=
    ComputableInPolyTime.filterWith
      (hrel.comp ((tf.fst'.fst'.prod tf.snd').prod ts))
      ComputableInPolyTime.id' (hact.comp yf.fst')
  have hstep : ComputableInPolyTime (fun y : (α × List (List ℕ)) × ℕ ↦
      (y.1.1, if y.1.2.any (fun c ↦ decide (y.2 ∈ c)) then y.1.2
        else y.1.2 ++ [(actFn y.1.1).filter (rel y.1.1 y.2)]))
      encSU encSt :=
    (yf.fst'.prod (hany.ite yf.snd'
      ((ComputableInPolyTime.listAppend encLU).comp
        (yf.snd'.prod ((polytime_listSingleton encLU).comp hnew))))).of_enc_eq fun _ ↦ rfl
  obtain ⟨Cb, kb, hbnd⟩ := hact_bound
  have hfold := ComputableInPolyTime.foldl' hact
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (encOut := encLLU) []))
    (step := fun (q : α × List (List ℕ)) (p : ℕ) ↦
      (q.1, if q.2.any (fun c ↦ decide (p ∈ c)) then q.2
        else q.2 ++ [(actFn q.1).filter (rel q.1 p)]))
    hstep
    (B := fun x ↦ 2 * (encA x).length + 1 +
      (Cb * ((encA x).length + 1) ^ kb) *
        (2 * ((Cb * ((encA x).length + 1) ^ kb) *
          (2 * (Cb * ((encA x).length + 1) ^ kb) + 1)) + 1))
    (by
      have hL : PolyBounded (fun x : α ↦ (encA x).length) (fun x : α ↦ (encA x).length) :=
        PolyBounded.self
      have hM : PolyBounded (fun x : α ↦ (encA x).length)
          (fun x : α ↦ Cb * ((encA x).length + 1) ^ kb) :=
        (PolyBounded.const Cb).mul ((hL.add (.const 1)).pow kb)
      exact (((PolyBounded.const 2).mul hL).add (.const 1)).add
        (hM.mul (((PolyBounded.const 2).mul
          (hM.mul (((PolyBounded.const 2).mul hM).add (.const 1)))).add (.const 1))))
    (fun x i _ ↦ by
      obtain ⟨hlen, hval⟩ := hbnd x
      set M := Cb * ((encA x).length + 1) ^ kb
      let stepFn : α × List (List ℕ) → ℕ → α × List (List ℕ) := fun q p ↦
        (q.1, if q.2.any (fun c ↦ decide (p ∈ c)) then q.2
          else q.2 ++ [(actFn q.1).filter (rel q.1 p)])
      have hinv : ∀ ls : List ℕ,
          (ls.foldl stepFn (x, [])).1 = x ∧ (ls.foldl stepFn (x, [])).2.length ≤ ls.length ∧
            ∀ c ∈ (ls.foldl stepFn (x, [])).2, c.length ≤ M ∧ ∀ q ∈ c, q ≤ M := by
        intro ls; induction ls using List.reverseRecOn with
        | nil => exact ⟨rfl, le_rfl, by simp⟩
        | append_singleton rs p ih =>
          obtain ⟨h1, h2, h3⟩ := ih
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only [stepFn]
          rw [h1]
          split_ifs
          · exact ⟨rfl, h2.trans (by simp), h3⟩
          · refine ⟨rfl, ?_, fun c hc ↦ ?_⟩
            · rw [List.length_append, List.length_singleton,
                List.length_append, List.length_singleton]
              exact Nat.succ_le_succ h2
            rcases List.mem_append.1 hc with hm | hm
            · exact h3 c hm
            · rw [List.mem_singleton.1 hm]
              exact ⟨(List.length_filter_le _ _).trans hlen,
                fun q hq ↦ hval q (List.mem_filter.1 hq).1⟩
      obtain ⟨h1, h2, h3⟩ := hinv ((actFn x).take i)
      have htk_le : ((actFn x).take i).length ≤ M := (List.length_take_le' i _).trans hlen
      have hcls_len := length_encList_le encLU _ (b := M * (2 * M + 1)) fun c hc ↦ by
        obtain ⟨hcl, hcv⟩ := h3 c hc
        exact (length_encList_le encUnary c (b := M) fun q hq ↦ by
          simpa [encUnary_apply] using hcv q hq).trans (Nat.mul_le_mul_right _ hcl)
      change (encPair encA encLLU (((actFn x).take i).foldl stepFn (x, []))).length ≤ _
      rw [length_encPair, h1]
      exact Nat.add_le_add_left
        (hcls_len.trans (Nat.mul_le_mul_right _ (h2.trans htk_le))) _)
  refine hfold.snd'.of_enc_eq fun x ↦ congrArg encLLU ?_
  have hpush : ∀ (ls : List ℕ) (acc : List (List ℕ)),
      ls.foldl (fun cls p ↦ if cls.any (fun c ↦ decide (p ∈ c)) then cls
        else cls ++ [(actFn x).filter (rel x p)]) acc =
      (ls.foldl (fun (q : α × List (List ℕ)) p ↦
        (q.1, if q.2.any (fun c ↦ decide (p ∈ c)) then q.2
          else q.2 ++ [(actFn q.1).filter (rel q.1 p)])) (x, acc)).2 := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons p ls ih =>
      intro acc; dsimp only [List.foldl_cons]
      exact ih _
  exact hpush _ []

/-- Polynomial-time computability of `buildPermClasses`. -/
theorem polytime_buildPermClasses (m minCard maxCard : ℕ) :
    ComputableInPolyTime (fun r : ℕ × RawNet ↦ buildPermClasses r.1 m minCard maxCard r.2)
      (encPair encUnary encRawNet) (encList (encList encUnary)) := by
  let encA := encPair encUnary encRawNet
  have hact : ComputableInPolyTime (fun r : ℕ × RawNet ↦
      (List.range r.1).filter fun p ↦
        let sz := (netDomIndices r.1 m r.2 p).length
        decide (minCard ≤ sz ∧ (maxCard = 0 ∨ sz ≤ maxCard)))
      encA (encList encUnary) := by
    have hsz : ComputableInPolyTime (fun x : (ℕ × RawNet) × ℕ ↦
        (netDomIndices x.1.1 m x.1.2 x.2).length) (encPair encA encUnary) encUnary :=
      (ComputableInPolyTime.length_list encUnary).comp (polytime_netDomIndices m)
    have hge := ComputableInPolyTime.unary_le'
      (ComputableInPolyTime.const (encOut := encUnary) minCard) hsz
    have hle := ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.const (encOut := encBool) (decide (maxCard = 0)))
      (ComputableInPolyTime.unary_le' hsz
        (ComputableInPolyTime.const (encOut := encUnary) maxCard))
    have hp : ComputableInPolyTime (fun x : (ℕ × RawNet) × ℕ ↦
        let sz := (netDomIndices x.1.1 m x.1.2 x.2).length
        decide (minCard ≤ sz ∧ (maxCard = 0 ∨ sz ≤ maxCard)))
        (encPair encA encUnary) encBool :=
      (ComputableInPolyTime.bool_and' hge hle).of_enc_eq fun x ↦ congrArg encBool (by
        by_cases h1 : minCard ≤ (netDomIndices x.1.1 m x.1.2 x.2).length <;>
          by_cases h2 : maxCard = 0 <;>
          by_cases h3 : (netDomIndices x.1.1 m x.1.2 x.2).length ≤ maxCard <;>
          simp [h1, h2, h3])
    exact ComputableInPolyTime.filterWith hp ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encRawNet))
  have yf := ComputableInPolyTime.fst (encPair encA encUnary) encUnary
  have ys := ComputableInPolyTime.snd (encPair encA encUnary) encUnary
  refine polytime_equivClasses hact ⟨1, 1, fun r ↦ ?_⟩
    ((polytime_netIsPerm m).comp (yf.fst'.prod (yf.snd'.prod ys)))
  have hr1 : r.1 ≤ (encA r).length + 1 := by
    rw [length_encPair]; simp only [encUnary_apply, List.length_replicate]; omega
  simp only [one_mul, pow_one]
  exact ⟨(List.length_filter_le _ _).trans (by rw [List.length_range]; exact hr1),
    fun p hp ↦ (List.mem_range.1 (List.mem_filter.1 hp).1).le.trans hr1⟩

/-- Polynomial-time computability of `netPermPartner`. -/
theorem polytime_netPermPartner (m : ℕ) :
    let encA := encPair (encPair encUnary encRawNet)
      (encPair (encPair encUnary encUnary) encUnary)
    ComputableInPolyTime (fun r : (ℕ × RawNet) × ((ℕ × ℕ) × ℕ) ↦
      netPermPartner r.1.1 m r.1.2 r.2.1.1 r.2.1.2 r.2.2) encA encUnary := by
  intro encA
  have xf := ComputableInPolyTime.fst encA encUnary
  have xs := ComputableInPolyTime.snd encA encUnary
  have hflt := ComputableInPolyTime.filterWith
    ((polytime_netEntry m).comp (xf.fst'.prod (xf.snd'.fst'.prod (xf.snd'.snd'.prod xs))))
    ComputableInPolyTime.id'
    (ComputableInPolyTime.const (encOut := encList encUnary) (List.range m))
  refine ((ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp
    hflt).of_enc_eq fun r ↦ congrArg encUnary ?_
  have hhd : ∀ (ls : List ℕ) (p : ℕ → Bool),
      (ls.find? p).getD 0 = (ls.filter p).headD 0 := by
    intro ls p; induction ls with
    | nil => rfl
    | cons a as ih =>
      rw [List.find?_cons, List.filter_cons]
      cases p a
      · exact ih
      · rfl
  exact hhd _ _

/-- Polynomial-time computability of `getLastD 0` on `List ℕ`. -/
theorem polytime_getLastD0 :
    ComputableInPolyTime (fun g : List ℕ ↦ g.getLastD 0) (encList encUnary) encUnary :=
  ((ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp
    (ComputableInPolyTime.listReverse encUnary)).of_enc_eq fun g ↦ congrArg encUnary (by
      induction g using List.reverseRecOn with
      | nil => rfl
      | append_singleton rs a _ => simp)

private theorem polytime_cpcSubsOne :
    ComputableInPolyTime (fun g : List ℕ ↦
      let rep := g.getLastD 0
      (g.filter fun j ↦ decide (j ≠ rep)).map fun j ↦ (j, rep))
      (encList encUnary) (encList (encPair encUnary encUnary)) := by
  let encLU := encList encUnary
  let encUU := encPair encUnary encUnary
  have xf := ComputableInPolyTime.fst encLU encUnary
  have xs := ComputableInPolyTime.snd encLU encUnary
  have hflt := ComputableInPolyTime.filterWith
    ((ComputableInPolyTime.bool_not.comp
      (polytime_unaryEq.comp (xs.prod (polytime_getLastD0.comp xf)))).of_enc_eq
      fun x ↦ congrArg encBool (by
        change (!decide (x.2 = x.1.getLastD 0)) = decide (x.2 ≠ x.1.getLastD 0)
        by_cases h : x.2 = x.1.getLastD 0 <;> simp [h]))
    ComputableInPolyTime.id' ComputableInPolyTime.id'
  exact (ComputableInPolyTime.mapWith
    (xs.prod (polytime_getLastD0.comp xf))
    ComputableInPolyTime.id' hflt).of_enc_eq fun _ ↦ rfl

private theorem polytime_getLastDN :
    ComputableInPolyTime (fun x : ℕ × List ℕ ↦ x.2.getLastD x.1)
      (encPair encUnary (encList encUnary)) encUnary := by
  let encLU := encList encUnary
  have nf := ComputableInPolyTime.fst encUnary encLU
  have ns := ComputableInPolyTime.snd encUnary encLU
  exact (((ComputableInPolyTime.listIsEmpty' encUnary).comp ns).ite
    nf (polytime_getLastD0.comp ns)).of_enc_eq fun ⟨_, g⟩ ↦ congrArg encUnary (by
      induction g using List.reverseRecOn with
      | nil => rfl
      | append_singleton _ _ _ => simp)

private def cpcIdGroups (m : ℕ) (r : (ℕ × RawNet) × List ℕ) : List (List ℕ) :=
  r.2.foldl (fun gs p ↦ if gs.any (fun g ↦ p ∈ g) then gs
    else gs ++ [r.2.filter fun u ↦ netIsIdentity r.1.1 m r.1.2 p u]) []

private def cpcIdRel (m : ℕ) (r : (ℕ × RawNet) × List ℕ) (p q : ℕ) : Bool :=
  netIsIdentity r.1.1 m r.1.2 p q

private theorem polytime_cpcIdRel (m : ℕ) :
    let encA := encPair (encPair encUnary encRawNet) (encList encUnary)
    ComputableInPolyTime (fun y : (((ℕ × RawNet) × List ℕ) × ℕ) × ℕ ↦ cpcIdRel m y.1.1 y.1.2 y.2)
      (encPair (encPair encA encUnary) encUnary) encBool := by
  intro encA
  have rf := ComputableInPolyTime.fst (encPair encA encUnary) encUnary
  have rs := ComputableInPolyTime.snd (encPair encA encUnary) encUnary
  exact ((polytime_netIsIdentity m).comp (rf.fst'.fst'.prod (rf.snd'.prod rs))).of_enc_eq
    fun _ ↦ rfl

private theorem polytime_cpcIdGroups (m : ℕ) :
    let encA := encPair (encPair encUnary encRawNet) (encList encUnary)
    ComputableInPolyTime (cpcIdGroups m) encA (encList (encList encUnary)) := by
  intro encA
  let encNN := encPair encUnary encRawNet
  let encLU := encList encUnary
  have hbnd : ∃ C k, ∀ r : (ℕ × RawNet) × List ℕ,
      r.2.length ≤ C * ((encA r).length + 1) ^ k ∧
        ∀ p ∈ r.2, p ≤ C * ((encA r).length + 1) ^ k :=
    ⟨1, 1, fun r ↦ by
      simp only [one_mul, pow_one]
      have h2l : (encLU r.2).length ≤ (encA r).length :=
        length_le_encPair_right encNN encLU r
      refine ⟨(SizedListEncoding.length_le (encA := encUnary) (encL := encLU) r.2).trans
          (h2l.trans (Nat.le_succ _)), fun p hp ↦ ?_⟩
      have h1 : (encUnary p).length ≤ (encLU r.2).length :=
        length_le_encList_of_mem encUnary hp
      simp only [encUnary_apply, List.length_replicate] at h1; omega⟩
  exact polytime_equivClasses (encA := encA)
    (actFn := Prod.snd) (rel := cpcIdRel m)
    (ComputableInPolyTime.snd encNN encLU) hbnd (polytime_cpcIdRel m)

/-- Polynomial-time computability of `cpcColumnSplit`. -/
theorem polytime_cpcColumnSplit (m : ℕ) :
    let encA := encPair (encPair encUnary encRawNet) (encList encUnary)
    ComputableInPolyTime (fun r : (ℕ × RawNet) × List ℕ ↦
      cpcColumnSplit r.1.1 m r.1.2 r.2) encA
      (encPair (encList (encPair encUnary encUnary)) (encList encUnary)) := by
  intro encA
  let encNN := encPair encUnary encRawNet
  let encLU := encList encUnary
  let encUU := encPair encUnary encUnary
  have hgs := polytime_cpcIdGroups m
  have hsubs : ComputableInPolyTime
      (fun r : (ℕ × RawNet) × List ℕ ↦
        (cpcIdGroups m r).flatMap fun g ↦
          let rep := g.getLastD 0
          (g.filter fun j ↦ decide (j ≠ rep)).map fun j ↦ (j, rep))
      encA (encList encUU) :=
    ((ComputableInPolyTime.flatten encUU).comp
      ((ComputableInPolyTime.map polytime_cpcSubsOne).comp hgs)).of_enc_eq
      fun r ↦ congrArg (encList encUU) (by dsimp only [Function.comp_apply, List.flatMap_def])
  let encAU := encPair encA encUnary
  have zf := ComputableInPolyTime.fst encAU encLU
  have zs := ComputableInPolyTime.snd encAU encLU
  have hreps : ComputableInPolyTime (fun r : (ℕ × RawNet) × List ℕ ↦
      (List.range r.1.1).filter fun q ↦
        (cpcIdGroups m r).any fun g ↦ decide (g.getLastD r.1.1 = q))
      encA encLU :=
    (ComputableInPolyTime.filterWith
      (ComputableInPolyTime.anyWith
        (polytime_unaryEq.comp
          ((polytime_getLastDN.comp (zf.fst'.fst'.fst'.prod zs)).prod zf.snd'))
        ComputableInPolyTime.id' (hgs.comp (ComputableInPolyTime.fst encA encUnary)))
      ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encNN encLU).fst')).of_enc_eq
      fun _ ↦ rfl
  exact (hsubs.prod hreps).of_enc_eq fun r ↦ congrArg (encPair (encList encUU) encLU) (by
    rw [cpcColumnSplit_eq_pair]; rfl)

/-- Polynomial-time computability of `embedRawPoly`. -/
theorem polytime_embedRawPoly :
    ComputableInPolyTime (fun x : List ℕ × RawPoly ↦ embedRawPoly x.1 x.2)
      (encPair (encList encUnary) encRawPoly) encRawPoly := by
  let encLU := encList encUnary
  let encT := encPair encRawMonom encRat
  let encM := encPair encLU encRawMonom
  have hemb_m : ComputableInPolyTime (fun x : List ℕ × RawMonom ↦ embedRawMonom x.1 x.2)
      encM encRawMonom :=
    ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.listGetD (encA := encUnary) 0).comp
        ((ComputableInPolyTime.fst encM encUnary).fst'.prod
          (ComputableInPolyTime.snd encM encUnary)))
      ComputableInPolyTime.id' (ComputableInPolyTime.snd encLU encRawMonom)
  let encP := encPair encLU encRawPoly
  have pf := ComputableInPolyTime.fst encP encT
  have ps := ComputableInPolyTime.snd encP encT
  exact ComputableInPolyTime.mapWith
    ((hemb_m.comp (pf.fst'.prod ps.fst')).prod ps.snd')
    ComputableInPolyTime.id' (ComputableInPolyTime.snd encLU encRawPoly)

private theorem polytime_cpcClassRawGB (D : Finset ℚ) :
    let encA := encPair (encPair encUnary encRawNet) (encList encUnary)
    ComputableInPolyTime (fun r : (ℕ × RawNet) × List ℕ ↦
      cpcClassRawGB D r.1.1 r.1.2 r.2) encA (encList encRawPoly) := by
  intro encA
  let m := D.card
  let encNN := encPair encUnary encRawNet
  let encLU := encList encUnary
  let encUU := encPair encUnary encUnary
  let encT := encPair encRawMonom encRat
  have hsr := polytime_cpcColumnSplit m
  have hsubs := hsr.fst'; have hY := hsr.snd'
  have hp0 := (ComputableInPolyTime.headD (encA := encUnary) (encL := encLU) 0).comp
    (ComputableInPolyTime.snd encNN encLU)
  have hsp0 := (polytime_netDomIndices m).comp
    ((ComputableInPolyTime.fst encNN encLU).prod hp0)
  let encAU := encPair encA encUnary
  have wf := ComputableInPolyTime.fst encAU encUnary
  have ws := ComputableInPolyTime.snd encAU encUnary
  have hrow : ComputableInPolyTime (fun x : ((ℕ × RawNet) × List ℕ) × ℕ ↦
      (cpcColumnSplit x.1.1.1 m x.1.1.2 x.1.2).2.map fun y ↦
        netPermPartner x.1.1.1 m x.1.1.2 (x.1.2.headD 0) y x.2)
      encAU encLU :=
    ComputableInPolyTime.mapWith
      ((polytime_netPermPartner m).comp
        (wf.fst'.fst'.prod (((hp0.comp wf.fst').prod ws).prod wf.snd')))
      ComputableInPolyTime.id' (hY.comp (ComputableInPolyTime.fst encA encUnary))
  have hidx : ComputableInPolyTime (fun r : (ℕ × RawNet) × List ℕ ↦
      cpcIdxPts r.1.1 m r.1.2 r.2 (cpcColumnSplit r.1.1 m r.1.2 r.2).2)
      encA (encList encLU) :=
    ComputableInPolyTime.mapWith hrow ComputableInPolyTime.id' hsp0
  have hlocG := (cpcFGLMLookup_spec D).1.comp
    (((ComputableInPolyTime.length_list encUnary).comp hY).prod hidx)
  have hembG := ComputableInPolyTime.mapWith
    (polytime_embedRawPoly.comp
      ((hY.comp (ComputableInPolyTime.fst encA encRawPoly)).prod
        (ComputableInPolyTime.snd encA encRawPoly)))
    ComputableInPolyTime.id' hlocG
  have jf := ComputableInPolyTime.fst encUnary encUnary
  have js := ComputableInPolyTime.snd encUnary encUnary
  have hlin1 : ComputableInPolyTime (fun jr : ℕ × ℕ ↦
      ([([jr.1], (1 : ℚ)), ([jr.2], (-1 : ℚ))] : RawPoly))
      encUU encRawPoly :=
    ((ComputableInPolyTime.cons encT).comp
      ((((polytime_listSingleton encUnary).comp jf).prod
        (ComputableInPolyTime.const (encOut := encRat) (1 : ℚ))).prod
        ((polytime_listSingleton encT).comp
          (((polytime_listSingleton encUnary).comp js).prod
            (ComputableInPolyTime.const (encOut := encRat) (-1 : ℚ)))))).of_enc_eq fun _ ↦ rfl
  have hlinS := (ComputableInPolyTime.map hlin1).comp hsubs
  exact ((ComputableInPolyTime.listAppend encRawPoly).comp (hembG.prod hlinS)).of_enc_eq
    fun _ ↦ rfl

/-- Polynomial-time computability of `netHasEmptyDom`. -/
theorem polytime_netHasEmptyDom (m : ℕ) :
    ComputableInPolyTime (fun r : ℕ × RawNet ↦ netHasEmptyDom r.1 m r.2)
      (encPair encUnary encRawNet) encBool :=
  ComputableInPolyTime.anyWith
    ((ComputableInPolyTime.listIsEmpty' encUnary).comp (polytime_netDomIndices m))
    ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encRawNet))

/-- **Lemma 4.3** (`lem:GB of I_CPC_i`, `main.tex:895–921`):
Let `Γ : Language D` be a constraint language over a finite domain `D : Finset ℚ` closed under the
dual discriminator polymorphism. There is a polynomial-time algorithm (`allCPCRawGB`) that, given
any instance `C : Instance Γ`, outputs a finite set of polynomials `𝒢_CPC` such that whenever `C`
is satisfiable, `𝒢_CPC` is a `degLex` Gröbner basis of the sum `∑_{X_i ∈ cpcClasses C} I_{CPC_i}`
of all chained permutation constraint ideals, with every generator having total degree at most
`|D|`. -/
theorem lem_GB_of_I_CPC {D : Finset ℚ} {Γ : Language D} (hΓ : Γ.IsDualDiscriminatorClosed) :
    ComputableInPolyTime (fun C ↦ allCPCRawGB D (langProjTable Γ) (instanceToRaw Γ C))
      (encInstance Γ) (encList encRawPoly) ∧
      ∀ C : Instance Γ, C.solutions.Nonempty →
        _root_.MonomialOrder.degLex.IsGroebnerBasis
          ((((allCPCRawGB D (langProjTable Γ) (instanceToRaw Γ C)).map
            (rawToMvPoly C.numVars)).toFinset : Finset (MvPolynomial (Fin C.numVars) ℚ)) :
            Set (MvPolynomial (Fin C.numVars) ℚ))
          ((cpcClasses C).map (cpcClassIdeal C)).sum ∧
        (∀ g ∈ ((allCPCRawGB D (langProjTable Γ) (instanceToRaw Γ C)).map
            (rawToMvPoly C.numVars)).toFinset, g.totalDegree ≤ D.card) := by
  let encLU := encList encUnary
  have hnet : ComputableInPolyTime (fun ri : RawInstance ↦
      (ri.1, stabilizePC D.card (langProjTable Γ) ri))
      encRawInstance (encPair encUnary encRawNet) :=
    (ComputableInPolyTime.fst encUnary (encList encRawConstraint)).prod
      (polytime_stabilizePC D.card (langProjTable_wf Γ))
  have hcls := (polytime_buildPermClasses D.card 3 0).comp hnet
  have hall := (ComputableInPolyTime.flatten encRawPoly).comp
    (ComputableInPolyTime.mapWith
      ((polytime_cpcClassRawGB D).comp
        ((hnet.comp (ComputableInPolyTime.fst encRawInstance encLU)).prod
          (ComputableInPolyTime.snd encRawInstance encLU)))
      ComputableInPolyTime.id' hcls)
  have hraw : ComputableInPolyTime (allCPCRawGB D (langProjTable Γ))
      encRawInstance (encList encRawPoly) :=
    (((polytime_netHasEmptyDom D.card).comp hnet).ite
      (ComputableInPolyTime.const (encOut := encList encRawPoly) [])
      (polytime_canonBasis.comp hall)).of_enc_eq fun ri ↦
        congrArg (encList encRawPoly) (by
          change (if netHasEmptyDom ri.1 D.card (stabilizePC D.card (langProjTable Γ) ri) = true
              then [] else canonRawBasis ((cpcRawClasses ri.1 D.card
                (stabilizePC D.card (langProjTable Γ) ri)).flatMap
                (cpcClassRawGB D ri.1 (stabilizePC D.card (langProjTable Γ) ri)))) =
            allCPCRawGB D (langProjTable Γ) ri
          rfl)
  have hpoly : ComputableInPolyTime
      (fun C : Instance Γ ↦ allCPCRawGB D (langProjTable Γ) (instanceToRaw Γ C))
      (encInstance Γ) (encList encRawPoly) :=
    (hraw.comp (polytime_instanceToRaw Γ)).of_enc_eq fun _ ↦ rfl
  refine ⟨hpoly, fun C hsol_ne ↦ ?_⟩
  set n := C.numVars; set m := D.card
  set net := stabilizePC m (langProjTable Γ) (instanceToRaw Γ C)
  obtain ⟨_, hemp, _⟩ := stabilizePC_exact hΓ C
    (Or.inr (Bool.eq_false_iff.2 fun h ↦ hsol_ne.ne_empty (solutions_eq_empty_of_rawHasEmptyRel h)))
  have hne_b : netHasEmptyDom n m net = false := by
    cases hb : netHasEmptyDom n m net
    · rfl
    · exact absurd (hemp hb) hsol_ne.ne_empty
  have hdisj := (lem_X_CPCi_are_independent hΓ C hsol_ne).2.1
  set rawCls := cpcRawClasses n m net
  let toXi : List ℕ → Finset (Fin n) := fun xi ↦
    (xi.filterMap fun p ↦ if h : p < n then some ⟨p, h⟩ else none).toFinset
  let toGi : List ℕ → Finset (MvPolynomial (Fin n) ℚ) := fun xi ↦
    ((cpcClassRawGB D n net xi).map (rawToMvPoly n)).toFinset
  -- Induction across pairwise disjoint CPC classes using `isGroebnerBasis_union_of_disjoint`!
  have hunion : ∀ cls : List (List ℕ),
      (∀ xi ∈ cls, xi ∈ rawCls) → (cls.map toXi).Pairwise Disjoint →
      _root_.MonomialOrder.degLex.IsGroebnerBasis
        (((cls.flatMap (cpcClassRawGB D n net)).map (rawToMvPoly n)).toFinset : Set _)
        ((cls.map fun xi ↦ cpcClassIdeal C (toXi xi)).sum) ∧
      (∀ f ∈ ((cls.flatMap (cpcClassRawGB D n net)).map (rawToMvPoly n)).toFinset,
        f.vars ⊆ cls.foldr (fun xi acc ↦ toXi xi ∪ acc) ∅ ∧ f.totalDegree ≤ m) := by
    intro cls; induction cls with
    | nil =>
      intro _ _
      refine ⟨?_, by simp⟩
      simp only [List.flatMap_nil, List.map_nil, List.toFinset_nil, Finset.coe_empty,
        List.sum_nil]
      exact (_root_.MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree
        (by simp)).2 ⟨by simp, fun p hp hp0 ↦ absurd (Ideal.mem_bot.1 hp) hp0⟩
    | cons xi rest ih =>
      intro hsub hpw
      obtain ⟨hd_head, hpw_rest⟩ := List.pairwise_cons.1 hpw
      obtain ⟨hGB_r, hvars_r⟩ := ih (fun x hx ↦ hsub x (List.mem_cons_of_mem xi hx)) hpw_rest
      have hsp := cpcClassRawGB_spec hΓ C hne_b (hsub xi List.mem_cons_self)
      have hGB_1 := hsp.2.2.2.2.2.2.2.2.2.2.2
      have hraw1 := hsp.2.2.2.2.2.2.2.1
      have hdisj_vars : ∀ rs : List (List ℕ),
          (∀ y ∈ rs.map toXi, Disjoint (toXi xi) y) →
          Disjoint (toXi xi) (rs.foldr (fun x acc ↦ toXi x ∪ acc) ∅) := by
        intro rs; induction rs with
        | nil => intro _; simp
        | cons x2 rs' ihr =>
          intro hd
          simp only [List.foldr_cons, Finset.disjoint_union_right]
          exact ⟨hd _ (List.mem_map_of_mem (f := toXi) List.mem_cons_self),
            ihr fun y hy ↦ hd y (by
              obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
              exact List.mem_map_of_mem (f := toXi) (List.mem_cons_of_mem x2 hz))⟩
      have hset_eq : ((((xi :: rest).flatMap (cpcClassRawGB D n net)).map
            (rawToMvPoly n)).toFinset : Set (MvPolynomial (Fin n) ℚ)) =
          (toGi xi : Set (MvPolynomial (Fin n) ℚ)) ∪
            (((rest.flatMap (cpcClassRawGB D n net)).map (rawToMvPoly n)).toFinset :
              Set (MvPolynomial (Fin n) ℚ)) := by
        ext f; simp [toGi, List.flatMap_cons, List.map_append]
      rw [hset_eq, List.map_cons, List.sum_cons]
      have hGB_u := isGroebnerBasis_union_of_disjoint hGB_1 hGB_r fun g₁ hg₁ g₂ hg₂ ↦ by
        obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hg₁)
        have hv1 : (rawToMvPoly n r₁).vars ⊆ toXi xi := (hraw1 r₁ hr₁).2.2.2.2.1
        have hv2 := (hvars_r g₂ hg₂).1
        have hdsub : ∀ f : MvPolynomial (Fin n) ℚ,
            (_root_.MonomialOrder.degLex.degree f).support ⊆ f.vars := fun f p hp ↦ by
          have hf0 : f ≠ 0 := by rintro rfl; simp at hp
          rw [MvPolynomial.vars_def, Multiset.mem_toFinset, mem_degrees]
          exact ⟨_root_.MonomialOrder.degLex.degree f,
            mem_support_iff.1 (_root_.MonomialOrder.degLex.degree_mem_support hf0), hp⟩
        exact Disjoint.mono (fun p hp ↦ hv1 (hdsub _ hp))
          (fun p hp ↦ hv2 (hdsub _ hp)) (hdisj_vars rest hd_head)
      refine ⟨hGB_u, fun f hf ↦ ?_⟩
      simp only [List.flatMap_cons, List.map_append, List.toFinset_append,
        Finset.mem_union] at hf
      rcases hf with h1 | h2
      · obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h1)
        exact ⟨(hraw1 r₁ hr₁).2.2.2.2.1.trans Finset.subset_union_left,
          (hraw1 r₁ hr₁).2.2.2.2.2⟩
      · exact ⟨(hvars_r f h2).1.trans Finset.subset_union_right, (hvars_r f h2).2⟩
  obtain ⟨hGB_tot, hvars_tot⟩ := hunion rawCls (fun _ h ↦ h) hdisj
  have hcanon_set : (((allCPCRawGB D (langProjTable Γ) (instanceToRaw Γ C)).map
        (rawToMvPoly n)).toFinset) =
      (((rawCls.flatMap (cpcClassRawGB D n net)).map (rawToMvPoly n)).toFinset) := by
    have hall_eq : allCPCRawGB D (langProjTable Γ) (instanceToRaw Γ C) =
        canonRawBasis (rawCls.flatMap (cpcClassRawGB D n net)) := by
      rw [allCPCRawGB_eq_ite]
      have hri1 : (instanceToRaw Γ C).1 = n := rfl
      rw [hri1]
      exact ite_eq_right (by simp [hne_b, net, m])
    rw [hall_eq]
    exact canonRawBasis_toFinset_eq fun g hg ↦ by
      obtain ⟨xi, hxi, hgx⟩ := List.mem_flatMap.1 hg
      exact (cpcClassRawGB_spec hΓ C hne_b hxi).2.2.2.2.2.2.2.1 g hgx |>.1
  have hsum_eq : ((cpcClasses C).map (cpcClassIdeal C)).sum =
      (rawCls.map fun xi ↦ cpcClassIdeal C (toXi xi)).sum := by
    simp [cpcClasses_eq_map, List.map_map, Function.comp_def, toXi, rawCls, net, n, m]
  rw [hcanon_set, hsum_eq]
  exact ⟨hGB_tot, fun g hg ↦ (hvars_tot g hg).2⟩


/-! ### Polynomial-time computability and correctness of Algorithm 3 (Theorems 4.6 and 1.3) -/


/-- Poly-time computability of `rawDomainPoly p [a]` (degree 1). -/
theorem polytime_rawDomainPoly1 :
    ComputableInPolyTime (fun x : ℕ × ℚ ↦ rawDomainPoly x.1 [x.2])
      (encPair encUnary encRat) encRawPoly := by
  have hf := ComputableInPolyTime.fst encUnary encRat
  have hs := ComputableInPolyTime.snd encUnary encRat
  have hp := (polytime_listSingleton encUnary).comp hf
  have hc1 := ComputableInPolyTime.const (encIn := encPair encUnary encRat)
    (encOut := encRawPoly) [([], (1 : ℚ))]
  have h1 := polytime_rawPolyMonomMul.comp
    (((ComputableInPolyTime.const (encOut := encRat) (1 : ℚ)).prod hp).prod hc1)
  have h2 := polytime_rawPolySmul.comp (hs.prod hc1)
  exact (polytime_rawPolySub.comp (h1.prod h2)).of_enc_eq fun ⟨_, _⟩ ↦ rfl

/-- Poly-time computability of `rawDomainPoly p [b₁, b₂]` (degree 2). -/
theorem polytime_rawDomainPoly2 :
    ComputableInPolyTime (fun x : ℕ × (ℚ × ℚ) ↦ rawDomainPoly x.1 [x.2.1, x.2.2])
      (encPair encUnary (encPair encRat encRat)) encRawPoly := by
  let encRR := encPair encRat encRat
  have hf := ComputableInPolyTime.fst encUnary encRR
  have hs := ComputableInPolyTime.snd encUnary encRR
  have hstep1 := polytime_rawDomainPoly1.comp (hf.prod hs.fst')
  have hp := (polytime_listSingleton encUnary).comp hf
  have h1 := polytime_rawPolyMonomMul.comp
    (((ComputableInPolyTime.const (encOut := encRat) (1 : ℚ)).prod hp).prod hstep1)
  have h2 := polytime_rawPolySmul.comp (hs.snd'.prod hstep1)
  exact (polytime_rawPolySub.comp (h1.prod h2)).of_enc_eq fun ⟨_, _, _⟩ ↦ rfl

/-- Poly-time computability of `rawTwoFanPoly p q a b`. -/
theorem polytime_rawTwoFanPoly :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℚ × ℚ) ↦
      rawTwoFanPoly x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair encUnary encUnary) (encPair encRat encRat)) encRawPoly := by
  let encUU := encPair encUnary encUnary
  let encRR := encPair encRat encRat
  have hp := (ComputableInPolyTime.fst encUU encRR).fst'
  have hq := (ComputableInPolyTime.fst encUU encRR).snd'
  have ha := (ComputableInPolyTime.snd encUU encRR).fst'
  have hb := (ComputableInPolyTime.snd encUU encRR).snd'
  have hpq := (ComputableInPolyTime.cons encUnary).comp
    (hp.prod ((polytime_listSingleton encUnary).comp hq))
  have ht_pq := polytime_rawPolyMonom.comp
    (hpq.prod (ComputableInPolyTime.const (encOut := encRat) (1 : ℚ)))
  have ht_p := polytime_rawPolyMonom.comp (((polytime_listSingleton encUnary).comp hp).prod hb)
  have ht_q := polytime_rawPolyMonom.comp (((polytime_listSingleton encUnary).comp hq).prod ha)
  have ht_c := polytime_rawPolyConst.comp
    (polytime_ratNeg.comp (ComputableInPolyTime.rat_mul.comp (ha.prod hb)))
  exact (polytime_rawPolySub.comp
    ((polytime_rawPolySub.comp
      (ht_pq.prod (polytime_rawPolyAdd.comp (ht_p.prod ht_q)))).prod ht_c)).of_enc_eq
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

/-- Poly-time computability of `rawLinePoly j r a₁ b₁ a₂ b₂`. -/
theorem polytime_rawLinePoly :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × ((ℚ × ℚ) × (ℚ × ℚ)) ↦
      rawLinePoly x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encRat encRat) (encPair encRat encRat))) encRawPoly := by
  let encUU := encPair encUnary encUnary
  let encR4 := encPair (encPair encRat encRat) (encPair encRat encRat)
  have hf := ComputableInPolyTime.fst encUU encR4
  have hs := ComputableInPolyTime.snd encUU encR4
  have hj := hf.fst'; have hr := hf.snd'
  have ha1 := hs.fst'.fst'; have hb1 := hs.fst'.snd'
  have ha2 := hs.snd'.fst'; have hb2 := hs.snd'.snd'
  have hα := polytime_ratDiv.comp
    ((ComputableInPolyTime.rat_sub.comp (ha2.prod ha1)).prod
      (ComputableInPolyTime.rat_sub.comp (hb2.prod hb1)))
  have hβ := ComputableInPolyTime.rat_sub.comp
    (ha1.prod (ComputableInPolyTime.rat_mul.comp (hα.prod hb1)))
  have htj := polytime_rawPolyMonom.comp
    (((polytime_listSingleton encUnary).comp hj).prod
      (ComputableInPolyTime.const (encOut := encRat) (1 : ℚ)))
  have htr := polytime_rawPolyMonom.comp (((polytime_listSingleton encUnary).comp hr).prod hα)
  exact (polytime_rawPolySub.comp
    ((polytime_rawPolySub.comp (htj.prod htr)).prod (polytime_rawPolyConst.comp hβ))).of_enc_eq
    fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ ↦ rfl

/-- Polynomial-time computability of domain lookup `i ↦ dl.getD i 0`. -/
theorem polytime_dlLookup (dl : List ℚ) :
    ComputableInPolyTime (fun i : ℕ ↦ dl.getD i 0) encUnary encRat :=
  ((ComputableInPolyTime.listGetD (encA := encRat) 0).comp
    ((ComputableInPolyTime.const (encOut := encList encRat) dl).prod
      ComputableInPolyTime.id')).of_enc_eq fun _ ↦ rfl

private theorem polytime_size2ClassRawGB (dl : List ℚ) (m : ℕ) :
    let encA := encPair (encPair encUnary encRawNet) (encList encUnary)
    ComputableInPolyTime (fun x : (ℕ × RawNet) × List ℕ ↦
      size2ClassRawGB dl x.1.1 m x.1.2 x.2) encA (encList encRawPoly) := by
  intro encA
  let encNN := encPair encUnary encRawNet
  let encLU := encList encUnary
  have hr := polytime_getLastD0.comp (ComputableInPolyTime.snd encNN encLU)
  have hsr := (polytime_netDomIndices m).comp
    ((ComputableInPolyTime.fst encNN encLU).prod hr)
  have hb1i := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp
    (hsr.prod (ComputableInPolyTime.const (encOut := encUnary) 0))
  have hb2i := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp
    (hsr.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hb1 := (polytime_dlLookup dl).comp hb1i
  have hb2 := (polytime_dlLookup dl).comp hb2i
  have hdomR := polytime_rawDomainPoly2.comp (hr.prod (hb1.prod hb2))
  have hctx := ComputableInPolyTime.fst encA encUnary
  have hj := ComputableInPolyTime.snd encA encUnary
  have hflt := ComputableInPolyTime.filterWith
    ((ComputableInPolyTime.bool_not.comp
      (polytime_unaryEq.comp (hj.prod (hr.comp hctx)))).of_enc_eq fun y ↦ congrArg encBool (by
        change (!decide (y.2 = y.1.2.getLastD 0)) = decide (y.2 ≠ y.1.2.getLastD 0)
        by_cases h : y.2 = y.1.2.getLastD 0 <;> simp [h]))
    ComputableInPolyTime.id' (ComputableInPolyTime.snd encNN encLU)
  have ha1 := (polytime_dlLookup dl).comp ((polytime_netPermPartner m).comp
    (hctx.fst'.prod (((hr.comp hctx).prod hj).prod (hb1i.comp hctx))))
  have ha2 := (polytime_dlLookup dl).comp ((polytime_netPermPartner m).comp
    (hctx.fst'.prod (((hr.comp hctx).prod hj).prod (hb2i.comp hctx))))
  have hline1 := polytime_rawLinePoly.comp
    ((hj.prod (hr.comp hctx)).prod ((ha1.prod (hb1.comp hctx)).prod (ha2.prod (hb2.comp hctx))))
  have hlines := ComputableInPolyTime.mapWith hline1 ComputableInPolyTime.id' hflt
  exact ((ComputableInPolyTime.cons encRawPoly).comp (hdomR.prod hlines)).of_enc_eq
    fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private theorem polytime_netIsComplete (m : ℕ) :
    let encA := encPair (encPair encUnary encRawNet) (encPair encUnary encUnary)
    ComputableInPolyTime (fun r : (ℕ × RawNet) × (ℕ × ℕ) ↦
      netIsComplete r.1.1 m r.1.2 r.2.1 r.2.2) encA encBool := by
  intro encA
  let encNN := encPair encUnary encRawNet
  let encUU := encPair encUnary encUnary
  have hsp := (polytime_netDomIndices m).comp
    ((ComputableInPolyTime.fst encNN encUU).prod (ComputableInPolyTime.snd encNN encUU).fst')
  have hsq := (polytime_netDomIndices m).comp
    ((ComputableInPolyTime.fst encNN encUU).prod (ComputableInPolyTime.snd encNN encUU).snd')
  have hnep := ComputableInPolyTime.bool_not.comp
    ((ComputableInPolyTime.listIsEmpty' encUnary).comp hsp)
  have hneq := ComputableInPolyTime.bool_not.comp
    ((ComputableInPolyTime.listIsEmpty' encUnary).comp hsq)
  let encAU := encPair encA encUnary
  have yf := ComputableInPolyTime.fst encAU encUnary
  have ys := ComputableInPolyTime.snd encAU encUnary
  have hinner := (polytime_netEntry m).comp
    (yf.fst'.fst'.prod (yf.fst'.snd'.prod (yf.snd'.prod ys)))
  have houter := ComputableInPolyTime.allWith
    (ComputableInPolyTime.allWith hinner ComputableInPolyTime.id'
      (hsq.comp (ComputableInPolyTime.fst encA encUnary)))
    ComputableInPolyTime.id' hsp
  exact (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hnep hneq) houter).of_enc_eq
    fun _ ↦ rfl

/-- Polynomial-time computability of `crossTwoFanRawGB`. -/
theorem polytime_crossTwoFanRawGB (dl : List ℚ) (m : ℕ) :
    let encA := encPair (encPair encUnary encRawNet)
      (encPair (encList encUnary) (encList encUnary))
    ComputableInPolyTime (fun r : (ℕ × RawNet) × (List ℕ × List ℕ) ↦
      crossTwoFanRawGB dl r.1.1 m r.1.2 r.2.1 r.2.2) encA (encList encRawPoly) := by
  intro encA
  let encNN := encPair encUnary encRawNet
  let encUU := encPair encUnary encUnary
  let encLU := encList encUnary
  let encYZ := encPair encNN encUU
  have hsp := (polytime_netDomIndices m).comp
    ((ComputableInPolyTime.fst encNN encUU).prod (ComputableInPolyTime.snd encNN encUU).fst')
  have hsq := (polytime_netDomIndices m).comp
    ((ComputableInPolyTime.fst encNN encUU).prod (ComputableInPolyTime.snd encNN encUU).snd')
  let encYZU := encPair encYZ encUnary
  have hcands := (ComputableInPolyTime.flatten encUU).comp
    (ComputableInPolyTime.mapWith
      (ComputableInPolyTime.mapWith
        ((ComputableInPolyTime.fst encYZU encUnary).snd'.prod
          (ComputableInPolyTime.snd encYZU encUnary))
        ComputableInPolyTime.id' (hsq.comp (ComputableInPolyTime.fst encYZ encUnary)))
      ComputableInPolyTime.id' hsp)
  let encX := encPair encYZ encUU
  let encXU := encPair encX encUnary
  have hfan_ok : ComputableInPolyTime (fun x : ((ℕ × RawNet) × (ℕ × ℕ)) × (ℕ × ℕ) ↦
      let sp := netDomIndices x.1.1.1 m x.1.1.2 x.1.2.1
      let sq := netDomIndices x.1.1.1 m x.1.1.2 x.1.2.2
      sq.all (fun b ↦ netEntry x.1.1.1 m x.1.1.2 x.1.2.1 x.1.2.2 x.2.1 b) &&
      sp.all (fun a ↦ netEntry x.1.1.1 m x.1.1.2 x.1.2.1 x.1.2.2 a x.2.2) &&
      sp.all (fun a ↦ sq.all fun b ↦
        !netEntry x.1.1.1 m x.1.1.2 x.1.2.1 x.1.2.2 a b ||
        decide (a = x.2.1) || decide (b = x.2.2)))
      encX encBool := by
    have uf := ComputableInPolyTime.fst encX encUnary
    have us := ComputableInPolyTime.snd encX encUnary
    have hc1 := ComputableInPolyTime.allWith
      ((polytime_netEntry m).comp
        (uf.fst'.fst'.prod (uf.fst'.snd'.prod (uf.snd'.fst'.prod us))))
      ComputableInPolyTime.id' (hsq.comp (ComputableInPolyTime.fst encYZ encUU))
    have hc2 := ComputableInPolyTime.allWith
      ((polytime_netEntry m).comp
        (uf.fst'.fst'.prod (uf.fst'.snd'.prod (us.prod uf.snd'.snd'))))
      ComputableInPolyTime.id' (hsp.comp (ComputableInPolyTime.fst encYZ encUU))
    have zf := ComputableInPolyTime.fst encXU encUnary
    have zs := ComputableInPolyTime.snd encXU encUnary
    have hcell := ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_not.comp ((polytime_netEntry m).comp
          (zf.fst'.fst'.fst'.prod (zf.fst'.fst'.snd'.prod (zf.snd'.prod zs)))))
        (polytime_unaryEq.comp (zf.snd'.prod zf.fst'.snd'.fst')))
      (polytime_unaryEq.comp (zs.prod zf.fst'.snd'.snd'))
    have hc3 := ComputableInPolyTime.allWith
      (ComputableInPolyTime.allWith
        (hcell.of_enc_eq fun _ ↦ rfl)
        ComputableInPolyTime.id' (hsq.comp (ComputableInPolyTime.fst encX encUnary).fst'))
      ComputableInPolyTime.id' (hsp.comp (ComputableInPolyTime.fst encYZ encUU))
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc1 hc2) hc3
  have hmatches := ComputableInPolyTime.filterWith hfan_ok ComputableInPolyTime.id' hcands
  have hpair_list : ComputableInPolyTime (fun r : (ℕ × RawNet) × (ℕ × ℕ) ↦
      if netIsComplete r.1.1 m r.1.2 r.2.1 r.2.2 then ([] : List RawPoly)
      else match netFindTwoFan r.1.1 m r.1.2 r.2.1 r.2.2 with
        | none => []
        | some ab =>
            let a := dl.getD ab.1 0; let b := dl.getD ab.2 0
            if r.2.1 < r.2.2 then [rawTwoFanPoly r.2.1 r.2.2 a b]
            else if r.2.2 < r.2.1 then [rawTwoFanPoly r.2.2 r.2.1 b a]
            else [])
      encYZ (encList encRawPoly) := by
    have hab := (ComputableInPolyTime.headD (encA := encUU) (encL := encList encUU) (0, 0)).comp
      hmatches
    have ha := (polytime_dlLookup dl).comp hab.fst'
    have hb := (polytime_dlLookup dl).comp hab.snd'
    have hy := (ComputableInPolyTime.snd encNN encUU).fst'
    have hz := (ComputableInPolyTime.snd encNN encUU).snd'
    have hnil := ComputableInPolyTime.const (encIn := encYZ) (encOut := encList encRawPoly) []
    have hbody := (ComputableInPolyTime.unary_lt' hy hz).ite
      ((polytime_listSingleton encRawPoly).comp
        (polytime_rawTwoFanPoly.comp ((hy.prod hz).prod (ha.prod hb))))
      ((ComputableInPolyTime.unary_lt' hz hy).ite
        ((polytime_listSingleton encRawPoly).comp
          (polytime_rawTwoFanPoly.comp ((hz.prod hy).prod (hb.prod ha))))
        hnil)
    refine ((polytime_netIsComplete m).ite hnil
      (((ComputableInPolyTime.listIsEmpty' encUU).comp hmatches).ite hnil hbody)).of_enc_eq
      fun r ↦ congrArg (encList encRawPoly) ?_
    have hfind_flt : ∀ (ls : List (ℕ × ℕ)) (p : ℕ × ℕ → Bool),
        ls.find? p = (ls.filter p).head? := by
      intro ls p; induction ls with
      | nil => rfl
      | cons u us ih =>
        rw [List.find?_cons, List.filter_cons]
        cases p u
        · exact ih
        · rfl
    dsimp only [Function.comp_apply]
    cases netIsComplete r.1.1 m r.1.2 r.2.1 r.2.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [netFindTwoFan_eq_find, hfind_flt]
      have haux : ∀ l : List (ℕ × ℕ),
          (match l.head? with
            | none => ([] : List RawPoly)
            | some ab =>
                let a := dl.getD ab.1 0; let b := dl.getD ab.2 0
                if r.2.1 < r.2.2 then [rawTwoFanPoly r.2.1 r.2.2 a b]
                else if r.2.2 < r.2.1 then [rawTwoFanPoly r.2.2 r.2.1 b a]
                else []) =
          (if l.isEmpty = true then []
           else if decide (r.2.1 < r.2.2) = true then
             [rawTwoFanPoly r.2.1 r.2.2 (dl.getD (l.headD (0, 0)).1 0)
               (dl.getD (l.headD (0, 0)).2 0)]
           else if decide (r.2.2 < r.2.1) = true then
             [rawTwoFanPoly r.2.2 r.2.1 (dl.getD (l.headD (0, 0)).2 0)
               (dl.getD (l.headD (0, 0)).1 0)]
           else []) := fun l ↦ by
        cases l with
        | nil => rfl
        | cons ab _ =>
          by_cases h1 : r.2.1 < r.2.2
          · simp [h1]
          · by_cases h2 : r.2.2 < r.2.1 <;> simp [h1, h2]
      exact haux _
    · rfl
  let encAU := encPair encA encUnary
  have qf := ComputableInPolyTime.fst encAU encUnary
  have qs := ComputableInPolyTime.snd encAU encUnary
  have hinner := (ComputableInPolyTime.flatten encRawPoly).comp
    (ComputableInPolyTime.mapWith
      (hpair_list.comp (qf.fst'.fst'.prod (qf.snd'.prod qs)))
      ComputableInPolyTime.id' (ComputableInPolyTime.fst encA encUnary).snd'.snd')
  refine ((ComputableInPolyTime.flatten encRawPoly).comp
    (ComputableInPolyTime.mapWith hinner ComputableInPolyTime.id'
      (ComputableInPolyTime.snd encNN (encPair encLU encLU)).fst')).of_enc_eq
      fun r ↦ congrArg (encList encRawPoly) ?_
  have hfm : ∀ (ls : List ℕ) (g : ℕ → Option RawPoly),
      ls.filterMap g = ls.flatMap fun z ↦ match g z with | none => [] | some x => [x] := by
    intro ls g; induction ls with
    | nil => rfl
    | cons z zs ih =>
      cases gz : g z <;> simp [List.flatMap_cons, gz, ih]
  rw [crossTwoFanRawGB_eq_flatMap]
  dsimp only [Function.comp_apply]
  rw [List.flatMap_def]; congr 1; apply List.map_congr_left; intro y _
  rw [hfm, List.flatMap_def]; congr 1; apply List.map_congr_left; intro z _
  cases netIsComplete r.1.1 m r.1.2 y z
  · cases netFindTwoFan r.1.1 m r.1.2 y z
    · rfl
    · rename_i ab
      by_cases h1 : y < z
      · simp [h1]
      · by_cases h2 : z < y <;> simp [h1, h2]
  · rfl

/-- **Polynomial-time computability of Algorithm 3 (`dualDiscRawGB`)** on raw and typed
instances. -/
theorem polytime_dualDiscRawGB {D : Finset ℚ} (Γ : Language D) :
    ComputableInPolyTime (dualDiscRawGB D (langProjTable Γ))
      encRawInstance (encList encRawPoly) ∧
    ComputableInPolyTime (fun C : Instance Γ ↦
      dualDiscRawGB D (langProjTable Γ) (instanceToRaw Γ C))
      (encInstance Γ) (encList encRawPoly) := by
  let m := D.card; let dl := domList D; let tbl := langProjTable Γ
  let encLU := encList encUnary
  let encUU := encPair encUnary encUnary
  let encRU := encPair encRawInstance encUnary
  let encRL := encPair encRawInstance encLU
  have hn := ComputableInPolyTime.fst encUnary (encList encRawConstraint)
  have hnet := hn.prod (polytime_stabilizePC m (langProjTable_wf Γ))
  have hdomRU := (polytime_netDomIndices m).comp
    ((hnet.comp (ComputableInPolyTime.fst encRawInstance encUnary)).prod
      (ComputableInPolyTime.snd encRawInstance encUnary))
  have hsingVars : ComputableInPolyTime (fun ri : RawInstance ↦
      singletonRawVars ri.1 m (stabilizePC m tbl ri))
      encRawInstance (encList encUU) := by
    have hflt := ComputableInPolyTime.filterWith
      (polytime_unaryEq.comp
        (((ComputableInPolyTime.length_list encUnary).comp hdomRU).prod
          (ComputableInPolyTime.const (encOut := encUnary) 1)))
      ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hn)
    refine (ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.snd encRawInstance encUnary).prod
        ((ComputableInPolyTime.headD (encA := encUnary) (encL := encLU) 0).comp hdomRU))
      ComputableInPolyTime.id' hflt).of_enc_eq fun _ ↦ rfl
  have hsingG := (ComputableInPolyTime.map
    (polytime_rawDomainPoly1.comp
      ((ComputableInPolyTime.fst encUnary encUnary).prod
        ((polytime_dlLookup dl).comp (ComputableInPolyTime.snd encUnary encUnary))))).comp
    hsingVars
  have hpairRL := (hnet.comp (ComputableInPolyTime.fst encRawInstance encLU)).prod
    (ComputableInPolyTime.snd encRawInstance encLU)
  have hs2Cls := (polytime_buildPermClasses m 2 2).comp hnet
  have hs2G := (ComputableInPolyTime.flatten encRawPoly).comp
    (ComputableInPolyTime.mapWith ((polytime_size2ClassRawGB dl m).comp hpairRL)
      ComputableInPolyTime.id' hs2Cls)
  have hs2Reps := (ComputableInPolyTime.map
    ((polytime_listSingleton encUnary).comp polytime_getLastD0)).comp hs2Cls
  have hcpcCls := (polytime_buildPermClasses m 3 0).comp hnet
  have hcpcG := (ComputableInPolyTime.flatten encRawPoly).comp
    (ComputableInPolyTime.mapWith ((polytime_cpcClassRawGB D).comp hpairRL)
      ComputableInPolyTime.id' hcpcCls)
  have hcpcReps := ComputableInPolyTime.mapWith
    ((polytime_cpcColumnSplit m).snd'.comp hpairRL) ComputableInPolyTime.id' hcpcCls
  have hallReps := (ComputableInPolyTime.listAppend encLU).comp (hs2Reps.prod hcpcReps)
  have hrepRange := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encLU).comp hallReps)
  have hgetRep := ComputableInPolyTime.listGetD (encA := encLU) (encL := encList encLU) []
  let encRUU := encPair encRU encUnary
  have hfanInner := (ComputableInPolyTime.flatten encRawPoly).comp
    (ComputableInPolyTime.mapWith
      ((polytime_crossTwoFanRawGB dl m).comp
        ((hnet.comp (ComputableInPolyTime.fst encRU encUnary).fst').prod
          ((hgetRep.comp ((hallReps.comp (ComputableInPolyTime.fst encRU encUnary).fst').prod
              (ComputableInPolyTime.fst encRU encUnary).snd')).prod
            (hgetRep.comp ((hallReps.comp (ComputableInPolyTime.fst encRU encUnary).fst').prod
              (ComputableInPolyTime.snd encRU encUnary))))))
      ComputableInPolyTime.id'
      (ComputableInPolyTime.filterWith
        (ComputableInPolyTime.unary_lt'
          (ComputableInPolyTime.fst encRU encUnary).snd'
          (ComputableInPolyTime.snd encRU encUnary))
        ComputableInPolyTime.id'
        (hrepRange.comp (ComputableInPolyTime.fst encRawInstance encUnary))))
  have hfanG := (ComputableInPolyTime.flatten encRawPoly).comp
    (ComputableInPolyTime.mapWith hfanInner ComputableInPolyTime.id' hrepRange)
  have happ := ComputableInPolyTime.listAppend encRawPoly
  have hfull := polytime_canonBasis.comp
    (happ.comp ((happ.comp ((happ.comp (hsingG.prod hs2G)).prod hcpcG)).prod hfanG))
  have h1c := ComputableInPolyTime.const (encIn := encRawInstance)
    (encOut := encList encRawPoly) [[([], (1 : ℚ))]]
  have hraw : ComputableInPolyTime (dualDiscRawGB D tbl)
      encRawInstance (encList encRawPoly) :=
    ((polytime_rawHasEmptyRel tbl).ite h1c
      ((polytime_unaryEq.comp (hn.prod (ComputableInPolyTime.const (encOut := encUnary) 0))).ite
        (ComputableInPolyTime.const (encOut := encList encRawPoly) [])
        ((ComputableInPolyTime.const (encOut := encBool) (decide (m = 0))).ite h1c
          (((polytime_netHasEmptyDom m).comp hnet).ite h1c hfull)))).of_enc_eq
      fun ri ↦ congrArg (encList encRawPoly) (by
        rw [dualDiscRawGB_eq_ite]
        dsimp only [Function.comp_apply]
        cases rawHasEmptyRel tbl ri
        · by_cases h1 : ri.1 = 0
          · simp [h1]
          · by_cases h2 : D.card = 0
            · simp [h1, h2, m]
            · simp only [h1, h2, m, beq_iff_eq, decide_false, Bool.false_eq_true, ↓reduceIte]
              cases netHasEmptyDom ri.1 D.card (stabilizePC D.card tbl ri) <;> rfl
        · rfl)
  exact ⟨hraw, (hraw.comp (polytime_instanceToRaw Γ)).of_enc_eq fun _ ↦ rfl⟩

/-! ### Finite-set majority extension & tensor-product linear independence -/

/-- **Majority extension from any pairwise-consistent finite subset `s : Finset V`** in a finite
path-consistent binary network preserved by a majority polymorphism `f`. -/
theorem exists_solution_extending_finset {V D : Type*} [Finite V]
    {f : (Fin 3 → D) → D} (hf : IsMajorityOp f)
    {B : V → V → Set (D × D)} (hB : IsPathConsistentNetwork B)
    (hdom : ∀ v : V, ∃ a : D, (a, a) ∈ B v v)
    (hmaj : ∀ i j, IsBinaryPolymorphism f (B i j))
    (s : Finset V) (x₀ : V → D) (hx₀ : ∀ i ∈ s, ∀ j ∈ s, (x₀ i, x₀ j) ∈ B i j) :
    ∃ x : V → D, (∀ i ∈ s, x i = x₀ i) ∧ ∀ i j : V, (x i, x j) ∈ B i j := by
  classical
  cases nonempty_fintype V
  -- One-step extension of any nonempty pairwise-consistent `s` to a fresh vertex `r`!
  have hone : ∀ (u : Finset V) (y : V → D),
      (∀ i ∈ u, ∀ j ∈ u, (y i, y j) ∈ B i j) → ∀ r : V,
      ∀ (t : Finset V), t.Nonempty → t ⊆ u → ∃ c : D, ∀ i ∈ t, (y i, c) ∈ B i r := by
    intro u y hy r t ht htu
    induction hk : t.card using Nat.strong_induction_on generalizing t with
    | ind k ih =>
      subst hk
      by_cases hle : t.card ≤ 2
      · obtain ⟨i, hi⟩ := ht
        by_cases h1 : (t.erase i).Nonempty
        · obtain ⟨j, hj⟩ := h1
          have hju := htu (Finset.mem_of_mem_erase hj)
          obtain ⟨c, hic, hcj⟩ := hB.comp i r j (y i) (y j) (hy i (htu hi) j hju)
          refine ⟨c, fun v hv ↦ ?_⟩
          by_cases hvi : v = i
          · exact hvi ▸ hic
          · by_cases hvj : v = j
            · exact hvj ▸ hB.symm r j c (y j) hcj
            · have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
              have hsub : ({i, j, v} : Finset V) ⊆ t := fun z hz ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                exacts [hi, Finset.mem_of_mem_erase hj, hv]
              have hcard : ({i, j, v} : Finset V).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [hij, Ne.symm hvi]),
                  Finset.card_insert_of_notMem (by simp [Ne.symm hvj]), Finset.card_singleton]
              have := Finset.card_le_card hsub; omega
        · obtain ⟨c, hic, _⟩ := hB.comp i r i (y i) (y i) (hy i (htu hi) i (htu hi))
          refine ⟨c, fun v hv ↦ ?_⟩
          by_cases hvi : v = i
          · exact hvi ▸ hic
          · exact absurd ⟨v, Finset.mem_erase.2 ⟨hvi, hv⟩⟩ h1
      · have hgt : 2 < t.card := lt_of_not_ge hle
        obtain ⟨i₁, hi₁⟩ := Finset.card_pos.1 (by omega : 0 < t.card)
        obtain ⟨i₂, hi₂e⟩ := Finset.card_pos.1
          (by rw [Finset.card_erase_of_mem hi₁]; omega : 0 < (t.erase i₁).card)
        obtain ⟨i₃, hi₃e⟩ := Finset.card_pos.1
          (by rw [Finset.card_erase_of_mem hi₂e, Finset.card_erase_of_mem hi₁]; omega :
            0 < ((t.erase i₁).erase i₂).card)
        have h12 : i₁ ≠ i₂ := (Finset.ne_of_mem_erase hi₂e).symm
        have hi₂ : i₂ ∈ t := Finset.mem_of_mem_erase hi₂e
        have h23 : i₂ ≠ i₃ := (Finset.ne_of_mem_erase hi₃e).symm
        have h13 : i₁ ≠ i₃ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi₃e)).symm
        have hi₃ : i₃ ∈ t := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₃e)
        obtain ⟨c₁, hc₁⟩ := ih _ (Finset.card_erase_lt_of_mem hi₁) (t.erase i₁)
          ⟨i₂, Finset.mem_erase.2 ⟨h12.symm, hi₂⟩⟩ ((Finset.erase_subset _ _).trans htu) rfl
        obtain ⟨c₂, hc₂⟩ := ih _ (Finset.card_erase_lt_of_mem hi₂) (t.erase i₂)
          ⟨i₁, Finset.mem_erase.2 ⟨h12, hi₁⟩⟩ ((Finset.erase_subset _ _).trans htu) rfl
        obtain ⟨c₃, hc₃⟩ := ih _ (Finset.card_erase_lt_of_mem hi₃) (t.erase i₃)
          ⟨i₁, Finset.mem_erase.2 ⟨h13, hi₁⟩⟩ ((Finset.erase_subset _ _).trans htu) rfl
        refine ⟨f ![c₁, c₂, c₃], fun i hi ↦ ?_⟩
        by_cases hk1 : i = i₁
        · subst hk1
          obtain ⟨w, _, hwr⟩ := hB.comp r i r c₁ c₁
            (hB.snd_diag (hc₁ i₂ (Finset.mem_erase.2 ⟨h12.symm, hi₂⟩)))
          have hm := hmaj i r (w, c₁) (y i, c₂) (y i, c₃) hwr
            (hc₂ i (Finset.mem_erase.2 ⟨h12, hi⟩)) (hc₃ i (Finset.mem_erase.2 ⟨h13, hi⟩))
          rwa [(hf (y i) w).2.2] at hm
        · by_cases hk2 : i = i₂
          · subst hk2
            obtain ⟨w, _, hwr⟩ := hB.comp r i r c₂ c₂
              (hB.snd_diag (hc₂ i₁ (Finset.mem_erase.2 ⟨h12, hi₁⟩)))
            have hm := hmaj i r (y i, c₁) (w, c₂) (y i, c₃)
              (hc₁ i (Finset.mem_erase.2 ⟨hk1, hi⟩)) hwr (hc₃ i (Finset.mem_erase.2 ⟨h23, hi⟩))
            rwa [(hf (y i) w).2.1] at hm
          · by_cases hk3 : i = i₃
            · subst hk3
              obtain ⟨w, _, hwr⟩ := hB.comp r i r c₃ c₃
                (hB.snd_diag (hc₃ i₁ (Finset.mem_erase.2 ⟨h13, hi₁⟩)))
              have hm := hmaj i r (y i, c₁) (y i, c₂) (w, c₃)
                (hc₁ i (Finset.mem_erase.2 ⟨hk1, hi⟩)) (hc₂ i (Finset.mem_erase.2 ⟨hk2, hi⟩)) hwr
              rwa [(hf (y i) w).1] at hm
            · have hm := hmaj i r (y i, c₁) (y i, c₂) (y i, c₃)
                (hc₁ i (Finset.mem_erase.2 ⟨hk1, hi⟩)) (hc₂ i (Finset.mem_erase.2 ⟨hk2, hi⟩))
                (hc₃ i (Finset.mem_erase.2 ⟨hk3, hi⟩))
              rwa [hf.idempotent (y i)] at hm
  -- Induct on `(Finset.univ \ s).card`!
  have hgrow : ∀ (rem : ℕ) (u : Finset V) (y : V → D),
      (Finset.univ \ u).card = rem →
      (∀ i ∈ u, ∀ j ∈ u, (y i, y j) ∈ B i j) →
      ∃ x : V → D, (∀ i ∈ u, x i = y i) ∧ ∀ i j : V, (x i, x j) ∈ B i j := by
    intro rem; induction rem with
    | zero =>
      intro u y h0 hy
      have huniv : ∀ v : V, v ∈ u := fun v ↦ by
        by_contra hv
        have : (Finset.univ \ u).Nonempty := ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hv⟩⟩
        exact this.card_pos.ne' h0
      exact ⟨y, fun _ _ ↦ rfl, fun i j ↦ hy i (huniv i) j (huniv j)⟩
    | succ rem ih =>
      intro u y hcard hy
      obtain ⟨r, hrm⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ \ u).card)
      have hru : r ∉ u := (Finset.mem_sdiff.1 hrm).2
      have hc_ex : ∃ c : D, (c, c) ∈ B r r ∧ ∀ i ∈ u, (y i, c) ∈ B i r := by
        by_cases hune : u.Nonempty
        · obtain ⟨c, hc⟩ := hone u y hy r u hune (Finset.Subset.refl u)
          obtain ⟨i₀, hi₀⟩ := hune
          exact ⟨c, hB.snd_diag (hc i₀ hi₀), hc⟩
        · obtain ⟨c, hcc⟩ := hdom r
          exact ⟨c, hcc, fun i hi ↦ absurd ⟨i, hi⟩ hune⟩
      obtain ⟨c, hcc, hc⟩ := hc_ex
      let y' := Function.update y r c
      have hrem' : (Finset.univ \ insert r u).card = rem := by
        have heq : Finset.univ \ insert r u = (Finset.univ \ u).erase r := by
          ext v; simp [Finset.mem_sdiff, Finset.mem_erase]
        rw [heq, Finset.card_erase_of_mem hrm, hcard]; rfl
      have hy' : ∀ i ∈ insert r u, ∀ j ∈ insert r u, (y' i, y' j) ∈ B i j := by
        intro i hi j hj
        rcases Finset.mem_insert.1 hi with rfl | hiu <;>
          rcases Finset.mem_insert.1 hj with rfl | hju
        · simpa [y'] using hcc
        · simpa [y', show j ≠ i from fun h ↦ hru (h ▸ hju)] using
            hB.symm j i (y j) c (hc j hju)
        · simpa [y', show i ≠ j from fun h ↦ hru (h ▸ hiu)] using hc i hiu
        · simpa [y', show i ≠ r from fun h ↦ hru (h ▸ hiu),
            show j ≠ r from fun h ↦ hru (h ▸ hju)] using hy i hiu j hju
      obtain ⟨x, hxu, hxall⟩ := ih (insert r u) y' hrem' hy'
      refine ⟨x, fun i hi ↦ ?_, hxall⟩
      rw [hxu i (Finset.mem_insert_of_mem hi)]
      simp [y', show i ≠ r from fun h ↦ hru (h ▸ hi)]
  exact hgrow _ s x₀ rfl hx₀

/-- **Tensor-product standard-monomial linear independence**:
given pairwise disjoint ascending representative lists `Y : Fin t → List ℕ` in `Fin n`, nonempty
local point sets `R α : Set (Fin (Y α).length → ℚ)`, and local standard monomial lists
`B α : List RawMonom` each linearly independent on `R α`, any polynomial `P ∈ ℚ[Fin n]` supported
on `∏_{α ∈ K} B α` (with no variables outside `⋃_{α ∈ K} Y α`) that vanishes on `∏_{α ∈ K} R α`
is identically zero. -/
theorem eq_zero_of_eval_product_zero {n t : ℕ}
    (Y : Fin t → List ℕ)
    (hY_sort : ∀ α, (Y α).Pairwise (· < ·))
    (hY_lt : ∀ α, ∀ y ∈ Y α, y < n)
    (hY_disj : ∀ α β, α ≠ β → ∀ y ∈ Y α, y ∉ Y β)
    (R : ∀ α : Fin t, Set (Fin (Y α).length → ℚ))
    (hR_ne : ∀ α, (R α).Nonempty)
    (B : Fin t → List RawMonom)
    (hB_lin : ∀ (α : Fin t) (Q : MvPolynomial (Fin (Y α).length) ℚ),
      (∀ μ ∈ Q.support, monomToRaw μ ∈ B α) → (∀ v ∈ R α, eval v Q = 0) → Q = 0) :
    ∀ (K : Finset (Fin t)) (P : MvPolynomial (Fin n) ℚ),
      (∀ γ ∈ P.support,
        (∀ p ∈ γ.support, ∃ α ∈ K, p.1 ∈ Y α) ∧
        (∀ α ∈ K, monomToRaw (restrictMonom (Y α) γ) ∈ B α)) →
      (∀ u : ∀ α : Fin t, Fin (Y α).length → ℚ, (∀ α ∈ K, u α ∈ R α) →
        ∀ w : Fin n → ℚ,
          (∀ (α : Fin t) (_ : α ∈ K) (i : Fin (Y α).length),
            w ⟨(Y α)[i.1], hY_lt α _ (List.getElem_mem i.2)⟩ = u α i) →
          eval w P = 0) →
      P = 0 := by
  classical
  let emb : ∀ α : Fin t, Fin (Y α).length → Fin n := fun α i ↦
    ⟨(Y α)[i.1], hY_lt α _ (List.getElem_mem i.2)⟩
  let u₀ : ∀ α : Fin t, Fin (Y α).length → ℚ := fun α ↦ (hR_ne α).choose
  have hu₀ : ∀ α, u₀ α ∈ R α := fun α ↦ (hR_ne α).choose_spec
  intro K
  induction K using Finset.induction_on with
  | empty =>
    intro P hsupp hev
    have hconst : P = C (P.coeff 0) := by
      ext γ
      by_cases hγ : γ = 0
      · subst hγ; simp
      · rw [coeff_C, ite_eq_right (Ne.symm hγ)]
        by_contra hnz
        obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 hγ
        obtain ⟨α, hα, _⟩ := (hsupp γ (mem_support_iff.2 hnz)).1 p hp
        exact Finset.notMem_empty α hα
    have h0 := hev u₀ (by simp) (fun _ ↦ 0) (by simp)
    rw [hconst, eval_C] at h0
    rw [hconst, h0, map_zero]
  | @insert α₀ K' hα₀ ih =>
    intro P hsupp hev
    by_contra hP_nz
    obtain ⟨γ₀, hγ₀⟩ := support_nonempty.2 hP_nz
    obtain ⟨hinj₀, happ₀, _, _, hle₀, _⟩ := restrictMonom_spec (hY_sort α₀) (hY_lt α₀)
    let outM : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) :=
      fun γ ↦ γ - (restrictMonom (Y α₀) γ).mapDomain (emb α₀)
    have hsplit : ∀ γ ∈ P.support,
        outM γ + (restrictMonom (Y α₀) γ).mapDomain (emb α₀) = γ ∧
        (∀ p ∈ (outM γ).support, ∃ β ∈ K', p.1 ∈ Y β) ∧
        (∀ β ∈ K', restrictMonom (Y β) (outM γ) = restrictMonom (Y β) γ) := by
      intro γ hγ
      refine ⟨tsub_add_cancel_of_le (hle₀ γ), fun p hp ↦ ?_, fun β hβ ↦ ?_⟩
      · have hpγ : p ∈ γ.support := Finsupp.mem_support_iff.2 fun h0 ↦
          Finsupp.mem_support_iff.1 hp (by simp [outM, h0])
        obtain ⟨β, hβm, hpY⟩ := (hsupp γ hγ).1 p hpγ
        rcases Finset.mem_insert.1 hβm with hβα | hβK
        · exfalso
          rw [hβα] at hpY
          obtain ⟨i, hi, he⟩ := List.getElem_of_mem hpY
          have hpe : p = emb α₀ ⟨i, hi⟩ := Fin.ext he.symm
          refine Finsupp.mem_support_iff.1 hp ?_
          dsimp only [outM]
          rw [hpe, Finsupp.tsub_apply, Finsupp.mapDomain_apply_of_injective hinj₀, happ₀]
          exact Nat.sub_self _
        · exact ⟨β, hβK, hpY⟩
      · have hne : α₀ ≠ β := fun h ↦ hα₀ (h ▸ hβ)
        ext j
        have happβ := (restrictMonom_spec (hY_sort β) (hY_lt β)).2.1
        rw [happβ, happβ, Finsupp.tsub_apply]
        have hnot : emb β j ∉ Set.range (emb α₀) := by
          rintro ⟨i, he⟩
          have hev' : (Y α₀)[i.1] = (Y β)[j.1] := congrArg Fin.val he
          exact hY_disj α₀ β hne (Y α₀)[i.1] (List.getElem_mem i.2)
            (hev'.symm ▸ List.getElem_mem j.2)
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, Nat.sub_zero]
    -- Fix `μ₀ := restrictMonom (Y α₀) γ₀`; slice `P` by any `v₀ ∈ R α₀` to get `S_{v₀} ∈ ℚ[Fin n]`
    -- supported on `K'`, which vanishes by `ih`, so the coefficient of `outM γ₀` vanishes on `R
    -- α₀`!
    set δ₀ := outM γ₀
    let Q : MvPolynomial (Fin (Y α₀).length) ℚ :=
      ∑ γ ∈ P.support.filter (fun γ ↦ outM γ = δ₀),
        monomial (restrictMonom (Y α₀) γ) (P.coeff γ)
    have hQ_supp : ∀ μ ∈ Q.support, monomToRaw μ ∈ B α₀ := fun μ hμ ↦ by
      have hnz := mem_support_iff.1 hμ; rw [coeff_sum] at hnz
      obtain ⟨γ, hγf, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      rw [coeff_monomial] at hc; split_ifs at hc with he
      · exact he ▸ (hsupp γ (Finset.mem_filter.1 hγf).1).2 α₀ (Finset.mem_insert_self _ _)
      · exact absurd rfl hc
    have hQ_ev : ∀ v₀ ∈ R α₀, eval v₀ Q = 0 := fun v₀ hv₀ ↦ by
      let Sv : MvPolynomial (Fin n) ℚ :=
        ∑ γ ∈ P.support,
          monomial (outM γ) (P.coeff γ * ∏ i, v₀ i ^ restrictMonom (Y α₀) γ i)
      have hSv_supp : ∀ δ ∈ Sv.support,
          (∀ p ∈ δ.support, ∃ β ∈ K', p.1 ∈ Y β) ∧
          (∀ β ∈ K', monomToRaw (restrictMonom (Y β) δ) ∈ B β) := fun δ hδ ↦ by
        have hnz := mem_support_iff.1 hδ; rw [coeff_sum] at hnz
        obtain ⟨γ, hγ, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
        rw [coeff_monomial] at hc; split_ifs at hc with he
        · obtain ⟨_, h1, h2⟩ := hsplit γ hγ
          exact ⟨he ▸ h1, fun β hβ ↦ by
            rw [← he, h2 β hβ]; exact (hsupp γ hγ).2 β (Finset.mem_insert_of_mem hβ)⟩
        · exact absurd rfl hc
      have hSv_ev : ∀ u : ∀ α, Fin (Y α).length → ℚ, (∀ β ∈ K', u β ∈ R β) →
          ∀ w : Fin n → ℚ, (∀ β (_ : β ∈ K') i, w (emb β i) = u β i) →
          eval w Sv = 0 := fun u hu w hw ↦ by
        let u' : ∀ α, Fin (Y α).length → ℚ := Function.update u α₀ v₀
        let w' : Fin n → ℚ := fun p ↦
          if h : ∃ i : Fin (Y α₀).length, emb α₀ i = p then v₀ h.choose else w p
        have hw'_α₀ : ∀ i, w' (emb α₀ i) = v₀ i := fun i ↦ by
          have hex : ∃ j, emb α₀ j = emb α₀ i := ⟨i, rfl⟩
          simp only [w', dite_eq_left hex]; rw [hinj₀ hex.choose_spec]
        have hw'_off : ∀ p, p.1 ∉ Y α₀ → w' p = w p := fun p hp ↦ by
          have hne : ¬ ∃ i, emb α₀ i = p := by
            rintro ⟨i, rfl⟩; exact hp (List.getElem_mem i.2)
          simp [w', hne]
        have hP0 := hev u' (fun β hβ ↦ by
            rcases Finset.mem_insert.1 hβ with rfl | hβK
            · simpa [u'] using hv₀
            · simpa [u', show β ≠ α₀ from fun h ↦ hα₀ (h ▸ hβK)] using hu β hβK)
          w' (fun β hβ i ↦ by
            rcases Finset.mem_insert.1 hβ with rfl | hβK
            · simpa [u'] using hw'_α₀ i
            · have hne : β ≠ α₀ := fun h ↦ hα₀ (h ▸ hβK)
              dsimp only [u']
              rw [hw'_off _ (hY_disj β α₀ hne _ (List.getElem_mem i.2)),
                Function.update_of_ne hne, hw β hβK i])
        have heq_ev : eval w Sv = eval w' P := by
          conv_rhs => rw [P.as_sum]
          simp only [Sv, map_sum, eval_monomial]
          refine Finset.sum_congr rfl fun γ hγ ↦ ?_
          obtain ⟨hsp, hout_p, _⟩ := hsplit γ hγ
          have hprod_split : γ.prod (fun p e ↦ w' p ^ e) =
              (outM γ).prod (fun p e ↦ w' p ^ e) *
                ((restrictMonom (Y α₀) γ).mapDomain (emb α₀)).prod (fun p e ↦ w' p ^ e) := by
            conv_lhs => rw [← hsp]
            exact @Finsupp.prod_add_index' (Fin n) ℕ ℚ _ _
              (outM γ) ((restrictMonom (Y α₀) γ).mapDomain (emb α₀))
              (fun p e ↦ w' p ^ e) (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
          rw [hprod_split]
          have h1 : (outM γ).prod (fun p e ↦ w p ^ e) = (outM γ).prod (fun p e ↦ w' p ^ e) :=
            Finset.prod_congr rfl fun p hp ↦ by
              dsimp only
              obtain ⟨β, hβK, hpβ⟩ := hout_p p hp
              rw [hw'_off p (hY_disj β α₀ (fun h ↦ hα₀ (h ▸ hβK)) _ hpβ)]
          have h2 : ((restrictMonom (Y α₀) γ).mapDomain (emb α₀)).prod (fun p e ↦ w' p ^ e) =
              ∏ i, v₀ i ^ restrictMonom (Y α₀) γ i := by
            rw [Finsupp.prod_mapDomain_index_inj hinj₀, Finsupp.prod]
            calc ∏ i ∈ (restrictMonom (Y α₀) γ).support, w' (emb α₀ i) ^ restrictMonom (Y α₀) γ i
                = ∏ i ∈ (restrictMonom (Y α₀) γ).support, v₀ i ^ restrictMonom (Y α₀) γ i :=
                  Finset.prod_congr rfl fun i _ ↦ by rw [hw'_α₀]
              _ = ∏ i, v₀ i ^ restrictMonom (Y α₀) γ i :=
                  Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
                    rw [Finsupp.notMem_support_iff.1 hi, pow_zero]
          rw [← h1, h2]; ring
        rw [heq_ev, hP0]
      have hSv0 : Sv = 0 := ih Sv hSv_supp hSv_ev
      have hc0 : Sv.coeff δ₀ = 0 := by rw [hSv0]; simp
      simp only [Sv, coeff_sum, coeff_monomial, ← Finset.sum_filter] at hc0
      have hQv : eval v₀ Q = ∑ γ ∈ P.support.filter (fun γ ↦ outM γ = δ₀),
          P.coeff γ * ∏ i, v₀ i ^ restrictMonom (Y α₀) γ i := by
        simp only [Q, map_sum, eval_monomial, Finsupp.prod]
        refine Finset.sum_congr rfl fun γ _ ↦ congrArg (P.coeff γ * ·)
          (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.1 hi, pow_zero])
      rw [hQv, hc0]
    have hQ0 : Q = 0 := hB_lin α₀ Q hQ_supp hQ_ev
    have hc0 : Q.coeff (restrictMonom (Y α₀) γ₀) = 0 := by rw [hQ0]; simp
    simp only [Q, coeff_sum, coeff_monomial] at hc0
    rw [Finset.sum_eq_single γ₀] at hc0
    · simp only [↓reduceIte] at hc0; exact mem_support_iff.1 hγ₀ hc0
    · intro γ hγf hne
      rw [ite_eq_right]; intro hreq
      obtain ⟨hγs, hout_eq⟩ := Finset.mem_filter.1 hγf
      exact hne (by rw [← (hsplit γ hγs).1, hout_eq, hreq, (hsplit γ₀ hγ₀).1])
    · intro hnot
      exact absurd (Finset.mem_filter (p := fun γ ↦ outM γ = δ₀).2 ⟨hγ₀, rfl⟩) hnot

/-! ### Exact Gröbner basis & degree `≤ |D|!` proof for Algorithm 3 (`dualDiscGB`) -/


end DualDiscPolyAndCPC

end Papers.arxiv_2410_22102
