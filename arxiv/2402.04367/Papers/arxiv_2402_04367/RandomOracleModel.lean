module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Alex Rusnak, Anton
   Yezhov, Kateryna Kuznetsova, Dzianis Kanonik, Oleksandr Domin, "Merkle Trees in Blockchain: A
   Study of Collision Probability and Security Implications", arXiv:2402.04367,
   https://arxiv.org/abs/2402.04367, DOI: https://doi.org/10.1016/j.iot.2024.101193. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2402_04367.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.DescFactorialExp
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.IID.Birthday
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ideal Cryptographic Hash (Random Oracle) Model for Merkle Trees (`arXiv:2402.04367`)

This module formalizes the probabilistic random-oracle derivations in Section 4.1 of
Kuznetsov et al., *Merkle Trees in Blockchain: A Study of Collision Probability and Security
Implications* (`arXiv:2402.04367`, lines 112–191 and 267–279).

An ideal `m`-bit cryptographic hash function is modeled as a uniform distribution
`PMF.uniformOfFintype (D → BitString m)` over all functions into `Cslib.BitString m` (`2 ^ m`
equiprobable outputs).

## Main results

- `Papers.arxiv_2402_04367.birthdayNoCollisionProb_eq_descFactorial`: Equivalence between
  Formula (3) and the falling-factorial ratio `(2^m).descFactorial s / (2^m)^s`.
- `Papers.arxiv_2402_04367.idealHash_collision_prob_eq_two_pow_neg`: For distinct inputs
  `d₁ ≠ d₂`, `P(H(d₁) = H(d₂)) = 2⁻ᵐ` (Section 4.1, line 116).
- `Papers.arxiv_2402_04367.idealHash_multi_collision_prob`: Exact Formula (3) birthday collision
  probability for `s` distinct inputs under an ideal `m`-bit hash function (line 278).
- `Papers.arxiv_2402_04367.merklePathRootLevel_injective_prob` and
  `Papers.arxiv_2402_04367.merklePathRootLevel_multi_collision_prob`: Unified `s`-input,
  depth-`k` Merkle path collision probability `1 - (∏_{i<s} (1 - i / 2ᵐ))^(k+1)` in the
  level-independent ideal hash model.
- `Papers.arxiv_2402_04367.merklePathRootLevel_collision_prob`: Exact Formula (1) in the
  level-independent ideal hash model (Section 4.1, lines 147, 166, 171, 189), along with
  level-by-level first-collision probabilities `(1 - 2⁻ᵐ)^t * 2⁻ᵐ` (lines 135–162).
- `Papers.arxiv_2402_04367.singleRandomOracle_merklePathRoot_collision_prob`: Exact Formula (1)
  for a single untagged random oracle `H : Q → BitString m` when leaves are domain-separated from
  internal node pairs and the sibling path has pairwise distinct hashes.
- `Papers.arxiv_2402_04367.singleRandomOracle_repeated_sibling_counterexample`: Concrete
  `m = 1, k = 2` counterexample showing that dropping both level domain separation and sibling
  distinctness yields collision probability `3 / 4 ≠ 7 / 8` under a single untagged random oracle.
- `Papers.arxiv_2402_04367.singleRandomOracle_nonvacuity_witness`: Non-degenerate intended-domain
  witness (`m = 4, k = 3`) showing all hypotheses of the single-oracle theorem hold jointly.
-/

public section

namespace Papers.arxiv_2402_04367

open Cslib Cslib.Probability.PMF

/-! ### Exact Falling-Factorial Identity for Formula (3) -/

/-- Formula (3) equals the falling-factorial probability `(2^m).descFactorial s / (2^m)^s`,
connecting the paper's product expression (Section 4.1, line 272) with
`Cslib.Probability.PMF.iid_uniformOfFintype_injective`. -/
theorem birthdayNoCollisionProb_eq_descFactorial (m s : ℕ) :
    birthdayNoCollisionProb m s = ((2 ^ m).descFactorial s : ℝ) / ((2 : ℝ) ^ m) ^ s := by
  have hcast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
  rw [← hcast, Nat.cast_descFactorial_div_pow (K := ℝ) (2 ^ m) s, birthdayNoCollisionProb_eq_prod]
  by_cases hs : s ≤ 2 ^ m
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ 2 ^ m := Nat.le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) hs
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [Nat.cast_sub hi', hcast, sub_div, div_self hpos.ne']
  · have hlt : 2 ^ m < s := Nat.lt_of_not_ge hs
    have hmem : 2 ^ m ∈ Finset.range s := Finset.mem_range.mpr hlt
    have hlhs : ∏ i ∈ Finset.range s, (1 - (i : ℝ) / (2 : ℝ) ^ m) = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [hcast, div_self hpos.ne', sub_self]
    have hrhs : ∏ i ∈ Finset.range s, (((2 ^ m - i : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ)) = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      simp only [Nat.sub_self, Nat.cast_zero, zero_div]
    rw [hlhs, hrhs]

/-- Formula (3) at `s = 2` equals `1 - 2⁻ᵐ`. -/
theorem birthdayNoCollisionProb_two (m : ℕ) :
    birthdayNoCollisionProb m 2 = 1 - (2 : ℝ)⁻¹ ^ m := by
  rw [birthdayNoCollisionProb_eq_prod, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero]
  simp only [Nat.cast_zero, zero_div, sub_zero, one_mul, Nat.cast_one, one_div, inv_pow]

/-! ### Ideal Hash Function (`k = 0`) Probabilities -/

/-- Under an ideal `m`-bit hash function `H : D → BitString m`, `s` pairwise distinct inputs
`d : Fin s ↪ D` produce pairwise distinct hashes with exact probability
`birthdayNoCollisionProb m s` (Formula (3), Section 4.1, line 272). -/
theorem idealHash_injective_prob {D : Type*} [Fintype D] [DecidableEq D] (m s : ℕ)
    (d : Fin s ↪ D) :
    ((uniformOfFintype (D → BitString m)).toOuterMeasure
      {H | Function.Injective (fun i ↦ H (d i))}).toReal =
      birthdayNoCollisionProb m s := by
  classical
  have hmap :
      (uniformOfFintype (D → BitString m)).map (fun H i ↦ H (d i)) =
        iid (uniformOfFintype (BitString m)) s := by
    rw [uniformOfFintype_pi_map_comp_embedding d, iid_uniformOfFintype]
  have hev :
      (uniformOfFintype (D → BitString m)).toOuterMeasure
        {H | Function.Injective (fun i ↦ H (d i))} =
      (iid (uniformOfFintype (BitString m)) s).toOuterMeasure
        {x | Function.Injective x} := by
    rw [← hmap, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hev, iid_uniformOfFintype_injective, BitString.card, birthdayNoCollisionProb_eq_descFactorial]
  push_cast
  rfl

/-- Under an ideal `m`-bit hash function `H : D → BitString m`, `s` distinct inputs collide with
exact probability `birthdayCollisionProb m s` (Section 4.1, line 278). -/
theorem idealHash_multi_collision_prob {D : Type*} [Fintype D] [DecidableEq D] (m s : ℕ)
    (d : Fin s ↪ D) :
    ((uniformOfFintype (D → BitString m)).toOuterMeasure
      {H | ¬ Function.Injective (fun i ↦ H (d i))}).toReal =
      birthdayCollisionProb m s := by
  have hcompl := toOuterMeasure_toReal_add_compl (uniformOfFintype (D → BitString m))
    {H : D → BitString m | Function.Injective (fun i ↦ H (d i))}
  change ((uniformOfFintype (D → BitString m)).toOuterMeasure
      {H | Function.Injective (fun i ↦ H (d i))}).toReal +
    ((uniformOfFintype (D → BitString m)).toOuterMeasure
      {H | ¬ Function.Injective (fun i ↦ H (d i))}).toReal = 1 at hcompl
  rw [idealHash_injective_prob m s d] at hcompl
  rw [birthdayCollisionProb_eq_one_sub]
  linarith

/-- Two-point embedding `Fin 2 ↪ D` from a pair of distinct elements `d₁ ≠ d₂`. -/
private def pairEmb {D : Type*} {d₁ d₂ : D} (hne : d₁ ≠ d₂) : Fin 2 ↪ D :=
  ⟨fun i ↦ if i = 0 then d₁ else d₂, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Identifying a two-input collision event `{x | eval x d₁ = eval x d₂}` with the non-injectivity
event along `pairEmb hne`. -/
private theorem set_eq_not_injective_pairEmb {Ω D β : Type*} (eval : Ω → D → β) {d₁ d₂ : D}
    (hne : d₁ ≠ d₂) :
    ({ω : Ω | eval ω d₁ = eval ω d₂}) =
      {ω | ¬ Function.Injective (fun i ↦ eval ω (pairEmb hne i))} := by
  have h0 : pairEmb hne 0 = d₁ := rfl
  have h1 : pairEmb hne 1 = d₂ := rfl
  have h0' : pairEmb hne ⟨0, by decide⟩ = d₁ := rfl
  have h1' : pairEmb hne ⟨1, by decide⟩ = d₂ := rfl
  ext ω
  simp only [Set.mem_ofPred_eq, Function.Injective]
  constructor
  · intro heq hinj
    have h01 : (0 : Fin 2) = 1 := hinj (by rw [h0, h1]; exact heq)
    exact absurd h01 (by decide)
  · intro hnot
    by_contra hneE
    apply hnot
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa only [h0', h1'] using hij) hneE
    · exact absurd (by simpa only [h0', h1'] using hij.symm) hneE
    · rfl

/-- For two distinct inputs `d₁ ≠ d₂`, an ideal `m`-bit hash function produces a collision
`H(d₁) = H(d₂)` with exact probability `2⁻ᵐ` (Section 4.1, line 116). -/
theorem idealHash_collision_prob_eq_two_pow_neg {D : Type*} [Fintype D] [DecidableEq D] (m : ℕ)
    {d₁ d₂ : D} (hne : d₁ ≠ d₂) :
    ((uniformOfFintype (D → BitString m)).toOuterMeasure {H | H d₁ = H d₂}).toReal =
      (2 : ℝ)⁻¹ ^ m := by
  rw [set_eq_not_injective_pairEmb (fun (H : D → BitString m) d ↦ H d) hne,
    idealHash_multi_collision_prob m 2 (pairEmb hne), birthdayCollisionProb_eq_one_sub,
    birthdayNoCollisionProb_two]
  ring

/-! ### Core Iterated Random-Function Collision Theorem -/

/-- Applying `k` level functions `f : Fin k → β → β` sequentially to an initial value `x : β`. -/
private def iterFun {β : Type*} : {k : ℕ} → (Fin k → β → β) → β → β
  | 0, _, x => x
  | _ + 1, f, x => f (Fin.last _) (iterFun (fun i ↦ f i.castSucc) x)

/-- Equivalence splitting `Fin (k + 1) → α` into its prefix `Fin k → α` and last coordinate `α`. -/
private def finSuccLastEquiv {α : Type*} (k : ℕ) :
    (Fin (k + 1) → α) ≃ (Fin k → α) × α where
  toFun f := (fun i ↦ f i.castSucc, f (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  right_inv p := by
    ext
    · simp only [Fin.snoc_castSucc]
    · simp only [Fin.snoc_last]

/-- Exact probability that `s` initial random `m`-bit digests remain pairwise distinct after `k`
independent random functions `f : Fin k → BitString m → BitString m`:
`(birthdayNoCollisionProb m s) ^ (k + 1)`. -/
private theorem iterFun_injective_prob (m s : ℕ) :
    ∀ k : ℕ,
      ((uniformOfFintype
        ((Fin s → BitString m) × (Fin k → BitString m → BitString m))).toOuterMeasure
          {p | Function.Injective (fun i ↦ iterFun p.2 (p.1 i))}).toReal =
        birthdayNoCollisionProb m s ^ (k + 1)
  | 0 => by
      have hev :
          (uniformOfFintype
            ((Fin s → BitString m) × (Fin 0 → BitString m → BitString m))).toOuterMeasure
              {p | Function.Injective (fun i ↦ iterFun p.2 (p.1 i))} =
          (iid (uniformOfFintype (BitString m)) s).toOuterMeasure
            {x | Function.Injective x} := by
        have hfst :
            (uniformOfFintype
              ((Fin s → BitString m) × (Fin 0 → BitString m → BitString m))).map Prod.fst =
              iid (uniformOfFintype (BitString m)) s := by
          rw [uniformOfFintype_prod_map_fst, iid_uniformOfFintype]
        rw [← hfst, PMF.toOuterMeasure_map_apply]
        rfl
      rw [hev, iid_uniformOfFintype_injective, BitString.card,
        birthdayNoCollisionProb_eq_descFactorial, pow_one]
      push_cast
      rfl
  | k + 1 => by
      classical
      let A := (Fin s → BitString m) × (Fin k → BitString m → BitString m)
      let B := BitString m → BitString m
      let e :
          ((Fin s → BitString m) × (Fin (k + 1) → BitString m → BitString m)) ≃ A × B :=
        { toFun := fun p ↦ ((p.1, fun i ↦ p.2 i.castSucc), p.2 (Fin.last k))
          invFun := fun q ↦ (q.1.1, (finSuccLastEquiv k).symm (q.1.2, q.2))
          left_inv := fun ⟨x, f⟩ ↦ by
            simp only [Prod.mk.injEq, true_and]
            exact (finSuccLastEquiv k).left_inv f
          right_inv := fun ⟨⟨x, g⟩, h⟩ ↦ by
            ext
            · rfl
            · simp only [finSuccLastEquiv, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc]
            · simp only [finSuccLastEquiv, Equiv.coe_fn_symm_mk, Fin.snoc_last] }
      let S : Set (A × B) :=
        {q | Function.Injective (fun i ↦ q.2 (iterFun q.1.2 (q.1.1 i)))}
      have hpull :
          (uniformOfFintype
            ((Fin s → BitString m) × (Fin (k + 1) → BitString m → BitString m))).toOuterMeasure
              {p | Function.Injective (fun i ↦ iterFun p.2 (p.1 i))} =
          (uniformOfFintype (A × B)).toOuterMeasure S := by
        rw [← uniformOfFintype_map_equiv e, PMF.toOuterMeasure_map_apply]
        rfl
      rw [hpull, ← uniformOfFintype_prod, toOuterMeasure_bind_toReal]
      have hinner : ∀ a : A,
          (((uniformOfFintype B).map (fun b ↦ (a, b))).toOuterMeasure S).toReal =
            if Function.Injective (fun i ↦ iterFun a.2 (a.1 i)) then
              birthdayNoCollisionProb m s
            else 0 := by
        intro a
        rw [PMF.toOuterMeasure_map_apply]
        by_cases ha : Function.Injective (fun i ↦ iterFun a.2 (a.1 i))
        · simp only [ha, ↓reduceIte]
          let emb : Fin s ↪ BitString m := ⟨fun i ↦ iterFun a.2 (a.1 i), ha⟩
          exact idealHash_injective_prob m s emb
        · simp only [ha, ↓reduceIte]
          have hempty : ((fun b : B ↦ (a, b)) ⁻¹' S) = ∅ := by
            ext b
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, S]
            intro hcomp
            exact ha (fun i j hij ↦ hcomp (congrArg b hij))
          simp [hempty]
      have hsum :
          ∑ a : A, (uniformOfFintype A a).toReal *
            (((uniformOfFintype B).map (fun b ↦ (a, b))).toOuterMeasure S).toReal =
          ((uniformOfFintype A).toOuterMeasure
            {a | Function.Injective (fun i ↦ iterFun a.2 (a.1 i))}).toReal *
            birthdayNoCollisionProb m s := by
        rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hinner a]
        simp only [Set.mem_ofPred_eq]
        split_ifs <;> ring
      rw [hsum, iterFun_injective_prob m s k]
      ring

/-! ### Level-Separated Ideal Hash Model (Formula (1) and Multi-Sample Generalization) -/

/-- Unified multi-sample Merkle path non-collision theorem in the level-independent ideal hash
model: for `s` distinct leaves `d : Fin s ↪ D` and any Merkle path `path : Fin k → BitString m`,
all `s` Merkle roots are pairwise distinct with exact probability
`(birthdayNoCollisionProb m s) ^ (k + 1)`. -/
theorem merklePathRootLevel_injective_prob {D : Type*} [Fintype D] [DecidableEq D] (m k s : ℕ)
    (d : Fin s ↪ D) (path : Fin k → BitString m) :
    ((uniformOfFintype
      ((D → BitString m) × (Fin k → BitString m × BitString m → BitString m))).toOuterMeasure
        {H | Function.Injective (fun i ↦ merklePathRootLevel H.1 H.2 (d i) path)}).toReal =
      birthdayNoCollisionProb m s ^ (k + 1) := by
  classical
  let eAll :
      (Fin s ⊕ (Fin k × BitString m)) ↪ (D ⊕ (Fin k × BitString m × BitString m)) :=
    ⟨Sum.map d (fun p ↦ (p.1, p.2, path p.1)), by
      rintro (i₁ | ⟨t₁, z₁⟩) (i₂ | ⟨t₂, z₂⟩) h <;> simp_all⟩
  let eDom :
      ((D → BitString m) × (Fin k → BitString m × BitString m → BitString m)) ≃
        ((D ⊕ (Fin k × BitString m × BitString m)) → BitString m) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _).symm).trans
      (Equiv.sumArrowEquivProdArrow _ _ _).symm
  let eCod :
      ((Fin s ⊕ (Fin k × BitString m)) → BitString m) ≃
        ((Fin s → BitString m) × (Fin k → BitString m → BitString m)) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _))
  let φ :
      ((D → BitString m) × (Fin k → BitString m × BitString m → BitString m)) →
        ((Fin s → BitString m) × (Fin k → BitString m → BitString m)) :=
    fun H ↦ (fun i ↦ H.1 (d i), fun t z ↦ H.2 t (z, path t))
  have hφ_eq : φ = fun H ↦ eCod (fun x ↦ eDom H (eAll x)) := by
    funext ⟨H₀, Hstep⟩
    ext i
    · rfl
    · rfl
  have hmap :
      (uniformOfFintype
        ((D → BitString m) × (Fin k → BitString m × BitString m → BitString m))).map φ =
      uniformOfFintype
        ((Fin s → BitString m) × (Fin k → BitString m → BitString m)) := by
    have hcomp : φ = eCod ∘ (fun (f : (D ⊕ (Fin k × BitString m × BitString m)) → BitString m) x ↦
        f (eAll x)) ∘ eDom := hφ_eq
    rw [hcomp, ← PMF.map_comp, ← PMF.map_comp, uniformOfFintype_map_equiv eDom,
      uniformOfFintype_pi_map_comp_embedding eAll, uniformOfFintype_map_equiv eCod]
  have hroot : ∀ (k' : ℕ) (H₀ : D → BitString m)
      (Hstep : Fin k' → BitString m × BitString m → BitString m)
      (p : Fin k' → BitString m) (i : Fin s),
      merklePathRootLevel H₀ Hstep (d i) p =
        iterFun (fun t z ↦ Hstep t (z, p t)) (H₀ (d i)) := by
    intro k'
    induction k' with
    | zero => intro H₀ Hstep p i; rw [merklePathRootLevel_zero]; rfl
    | succ k' ih =>
        intro H₀ Hstep p i
        rw [merklePathRootLevel_succ, ih H₀ (fun t ↦ Hstep t.castSucc) (fun t ↦ p t.castSucc) i]
        rfl
  have hev :
      (uniformOfFintype
        ((D → BitString m) × (Fin k → BitString m × BitString m → BitString m))).toOuterMeasure
          {H | Function.Injective (fun i ↦ merklePathRootLevel H.1 H.2 (d i) path)} =
      (uniformOfFintype
        ((Fin s → BitString m) × (Fin k → BitString m → BitString m))).toOuterMeasure
          {q | Function.Injective (fun i ↦ iterFun q.2 (q.1 i))} := by
    rw [← hmap, PMF.toOuterMeasure_map_apply]
    congr 1
    ext H
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ]
    simp only [hroot k H.1 H.2 path]
  rw [hev, iterFun_injective_prob m s k]

/-- Unified multi-sample Merkle path collision theorem: under level-independent ideal `m`-bit hash
functions, the probability that some pair among `s` distinct leaves collides at the root along a
path of length `k` is `1 - (birthdayNoCollisionProb m s) ^ (k + 1)`. -/
theorem merklePathRootLevel_multi_collision_prob {D : Type*} [Fintype D] [DecidableEq D]
    (m k s : ℕ) (d : Fin s ↪ D) (path : Fin k → BitString m) :
    ((uniformOfFintype
      ((D → BitString m) × (Fin k → BitString m × BitString m → BitString m))).toOuterMeasure
        {H | ¬ Function.Injective (fun i ↦ merklePathRootLevel H.1 H.2 (d i) path)}).toReal =
      1 - birthdayNoCollisionProb m s ^ (k + 1) := by
  have hcompl := toOuterMeasure_toReal_add_compl
    (uniformOfFintype
      ((D → BitString m) × (Fin k → BitString m × BitString m → BitString m)))
    {H | Function.Injective (fun i ↦ merklePathRootLevel H.1 H.2 (d i) path)}
  change _ + ((uniformOfFintype
      ((D → BitString m) × (Fin k → BitString m × BitString m → BitString m))).toOuterMeasure
        {H | ¬ Function.Injective (fun i ↦ merklePathRootLevel H.1 H.2 (d i) path)}).toReal = 1
    at hcompl
  rw [merklePathRootLevel_injective_prob m k s d path] at hcompl
  linarith

/-- **Formula (1) in the level-separated ideal hash model** (Section 4.1, lines 120–191): for any
two distinct inputs `d₁ ≠ d₂` and any Merkle path `path` of length `k`, the exact probability of a
root collision `r(d₁) = r(d₂)` is
`merkleCollisionProbStandard m k = 2⁻ᵐ + (1 - 2⁻ᵐ)(1 - (1 - 2⁻ᵐ)^k) = 1 - (1 - 2⁻ᵐ)^(k + 1)`. -/
theorem merklePathRootLevel_collision_prob {D : Type*} [Fintype D] [DecidableEq D] (m k : ℕ)
    {d₁ d₂ : D} (hne : d₁ ≠ d₂) (path : Fin k → BitString m) :
    ((uniformOfFintype
      ((D → BitString m) × (Fin k → BitString m × BitString m → BitString m))).toOuterMeasure
        {H | merklePathRootLevel H.1 H.2 d₁ path =
          merklePathRootLevel H.1 H.2 d₂ path}).toReal =
      merkleCollisionProbStandard m k := by
  rw [set_eq_not_injective_pairEmb
      (fun (H : (D → BitString m) × (Fin k → BitString m × BitString m → BitString m)) d ↦
        merklePathRootLevel H.1 H.2 d path) hne,
    merklePathRootLevel_multi_collision_prob m k 2 (pairEmb hne) path, birthdayNoCollisionProb_two,
    merkleCollisionProbStandard_eq_one_sub_pow]

/-- Exact `k = 1` specialization of Formula (1) (Section 4.1, line 147):
`P(r = r') = 2⁻ᵐ + (1 - 2⁻ᵐ) * 2⁻ᵐ`. -/
theorem merklePathRootLevel_collision_prob_one {D : Type*} [Fintype D] [DecidableEq D] (m : ℕ)
    {d₁ d₂ : D} (hne : d₁ ≠ d₂) (path : Fin 1 → BitString m) :
    ((uniformOfFintype
      ((D → BitString m) × (Fin 1 → BitString m × BitString m → BitString m))).toOuterMeasure
        {H | merklePathRootLevel H.1 H.2 d₁ path =
          merklePathRootLevel H.1 H.2 d₂ path}).toReal =
      (2 : ℝ)⁻¹ ^ m + (1 - (2 : ℝ)⁻¹ ^ m) * (2 : ℝ)⁻¹ ^ m := by
  rw [merklePathRootLevel_collision_prob m 1 hne path, merkleCollisionProbStandard_eq]
  ring

/-- Exact `k = 2` specialization of Formula (1) (Section 4.1, line 166):
`P(r = r') = 2⁻ᵐ + (1 - 2⁻ᵐ) * 2⁻ᵐ + (1 - 2⁻ᵐ)² * 2⁻ᵐ`. -/
theorem merklePathRootLevel_collision_prob_two {D : Type*} [Fintype D] [DecidableEq D] (m : ℕ)
    {d₁ d₂ : D} (hne : d₁ ≠ d₂) (path : Fin 2 → BitString m) :
    ((uniformOfFintype
      ((D → BitString m) × (Fin 2 → BitString m × BitString m → BitString m))).toOuterMeasure
        {H | merklePathRootLevel H.1 H.2 d₁ path =
          merklePathRootLevel H.1 H.2 d₂ path}).toReal =
      (2 : ℝ)⁻¹ ^ m + (1 - (2 : ℝ)⁻¹ ^ m) * (2 : ℝ)⁻¹ ^ m +
        (1 - (2 : ℝ)⁻¹ ^ m) ^ 2 * (2 : ℝ)⁻¹ ^ m := by
  rw [merklePathRootLevel_collision_prob m 2 hne path, merkleCollisionProbStandard_eq]
  ring

/-- Exact probability that the first collision between `d₁ ≠ d₂` along a level-separated path of
length `k + 1` occurs specifically at the last level `k + 1` (Section 4.1, lines 135–162):
`P(r_{k} ≠ r'_{k} ∧ r_{k+1} = r'_{k+1}) = (1 - 2⁻ᵐ)^(k + 1) * 2⁻ᵐ`. -/
theorem merklePathRootLevel_first_collision_last_prob {D : Type*} [Fintype D] [DecidableEq D]
    (m k : ℕ) {d₁ d₂ : D} (hne : d₁ ≠ d₂) (path : Fin (k + 1) → BitString m) :
    ((uniformOfFintype
      ((D → BitString m) × (Fin (k + 1) → BitString m × BitString m → BitString m))).toOuterMeasure
        {H | merklePathRootLevel H.1 (fun i ↦ H.2 i.castSucc) d₁ (fun i ↦ path i.castSucc) ≠
              merklePathRootLevel H.1 (fun i ↦ H.2 i.castSucc) d₂ (fun i ↦ path i.castSucc) ∧
            merklePathRootLevel H.1 H.2 d₁ path =
              merklePathRootLevel H.1 H.2 d₂ path}).toReal =
      (1 - (2 : ℝ)⁻¹ ^ m) ^ (k + 1) * (2 : ℝ)⁻¹ ^ m := by
  classical
  let μ := uniformOfFintype
    ((D → BitString m) × (Fin (k + 1) → BitString m × BitString m → BitString m))
  let Eprev : Set ((D → BitString m) × (Fin (k + 1) → BitString m × BitString m → BitString m)) :=
    {H | merklePathRootLevel H.1 (fun i ↦ H.2 i.castSucc) d₁ (fun i ↦ path i.castSucc) =
          merklePathRootLevel H.1 (fun i ↦ H.2 i.castSucc) d₂ (fun i ↦ path i.castSucc)}
  let Efull : Set ((D → BitString m) × (Fin (k + 1) → BitString m × BitString m → BitString m)) :=
    {H | merklePathRootLevel H.1 H.2 d₁ path = merklePathRootLevel H.1 H.2 d₂ path}
  let Enew : Set ((D → BitString m) × (Fin (k + 1) → BitString m × BitString m → BitString m)) :=
    {H | merklePathRootLevel H.1 (fun i ↦ H.2 i.castSucc) d₁ (fun i ↦ path i.castSucc) ≠
          merklePathRootLevel H.1 (fun i ↦ H.2 i.castSucc) d₂ (fun i ↦ path i.castSucc) ∧
        merklePathRootLevel H.1 H.2 d₁ path = merklePathRootLevel H.1 H.2 d₂ path}
  have hsub : Eprev ⊆ Efull := by
    intro H hH
    simp only [Set.mem_ofPred_eq, Eprev, Efull] at hH ⊢
    rw [merklePathRootLevel_succ, merklePathRootLevel_succ, hH]
  have hadd : (μ.toOuterMeasure Efull).toReal =
      (μ.toOuterMeasure Eprev).toReal + (μ.toOuterMeasure Enew).toReal := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    by_cases hp : H ∈ Eprev
    · have hf : H ∈ Efull := hsub hp
      have hn : H ∉ Enew := fun h ↦ h.1 hp
      simp [hp, hf, hn]
    · by_cases hf : H ∈ Efull
      · have hn : H ∈ Enew := ⟨hp, hf⟩
        simp [hp, hf, hn]
      · have hn : H ∉ Enew := fun h ↦ hf h.2
        simp [hp, hf, hn]
  have hprev_eq : (μ.toOuterMeasure Eprev).toReal = merkleCollisionProbStandard m k := by
    let e :
        ((D → BitString m) × (Fin (k + 1) → BitString m × BitString m → BitString m)) ≃
          (((D → BitString m) × (Fin k → BitString m × BitString m → BitString m)) ×
            (BitString m × BitString m → BitString m)) :=
      { toFun := fun H ↦ ((H.1, fun i ↦ H.2 i.castSucc), H.2 (Fin.last k))
        invFun := fun q ↦ (q.1.1, (finSuccLastEquiv k).symm (q.1.2, q.2))
        left_inv := fun ⟨H₀, Hstep⟩ ↦ by
          simp only [Prod.mk.injEq, true_and]
          exact (finSuccLastEquiv k).left_inv Hstep
        right_inv := fun ⟨⟨H₀, g⟩, h⟩ ↦ by
          ext
          · rfl
          · simp only [finSuccLastEquiv, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc]
          · simp only [finSuccLastEquiv, Equiv.coe_fn_symm_mk, Fin.snoc_last] }
    have hmap :
        μ.map (fun H ↦ (H.1, fun i ↦ H.2 i.castSucc)) =
          uniformOfFintype
            ((D → BitString m) × (Fin k → BitString m × BitString m → BitString m)) := by
      have hcomp :
          (fun H : (D → BitString m) × (Fin (k + 1) → BitString m × BitString m → BitString m) ↦
            (H.1, fun i ↦ H.2 i.castSucc)) = Prod.fst ∘ e := rfl
      rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv e, uniformOfFintype_prod_map_fst]
    have hm :
        μ.toOuterMeasure Eprev =
          (uniformOfFintype
            ((D → BitString m) × (Fin k → BitString m × BitString m → BitString m))).toOuterMeasure
              {H | merklePathRootLevel H.1 H.2 d₁ (fun i ↦ path i.castSucc) =
                    merklePathRootLevel H.1 H.2 d₂ (fun i ↦ path i.castSucc)} := by
      rw [← hmap, PMF.toOuterMeasure_map_apply]
      rfl
    rw [hm, merklePathRootLevel_collision_prob m k hne (fun i ↦ path i.castSucc)]
  have hfull_eq : (μ.toOuterMeasure Efull).toReal = merkleCollisionProbStandard m (k + 1) :=
    merklePathRootLevel_collision_prob m (k + 1) hne path
  have hdiff : merkleCollisionProbStandard m (k + 1) - merkleCollisionProbStandard m k =
      (1 - (2 : ℝ)⁻¹ ^ m) ^ (k + 1) * (2 : ℝ)⁻¹ ^ m := by
    rw [merkleCollisionProbStandard_eq_merkleCollisionProb,
      merkleCollisionProbStandard_eq_merkleCollisionProb, merkleCollisionProb_succ]
    ring
  linarith

/-! ### Single Untagged Random Oracle: Sufficient Conditions & Sharpness Counterexample -/

/-- Exact multi-sample Merkle path non-collision probability under a **single** untagged uniform
random oracle `H : Q → BitString m`, provided that `cat` is injective on pairs, leaves `d` are
domain-separated from internal pairs `cat z (path t)`, and sibling hashes `path` are pairwise
distinct. -/
theorem singleRandomOracle_merklePathRoot_injective_prob {Q : Type*} [Fintype Q] [DecidableEq Q]
    (m k s : ℕ) (cat : BitString m → BitString m → Q)
    (hcat : Function.Injective (Function.uncurry cat))
    (d : Fin s ↪ Q) (path : Fin k → BitString m) (hpath : Function.Injective path)
    (hsep : ∀ (i : Fin s) (z : BitString m) (t : Fin k), d i ≠ cat z (path t)) :
    ((uniformOfFintype (Q → BitString m)).toOuterMeasure
      {H | Function.Injective
        (fun i ↦ merklePathRoot H cat (d i) (List.ofFn path))}).toReal =
      birthdayNoCollisionProb m s ^ (k + 1) := by
  classical
  let eAll : (Fin s ⊕ (Fin k × BitString m)) ↪ Q :=
    ⟨Sum.elim d (fun p ↦ cat p.2 (path p.1)), by
      rintro (i₁ | ⟨t₁, z₁⟩) (i₂ | ⟨t₂, z₂⟩) h
      · exact congrArg Sum.inl (d.injective h)
      · exact absurd h (hsep i₁ z₂ t₂)
      · exact absurd h.symm (hsep i₂ z₁ t₁)
      · have hpair : (z₁, path t₁) = (z₂, path t₂) := hcat h
        have hz : z₁ = z₂ := congrArg Prod.fst hpair
        have ht : t₁ = t₂ := hpath (congrArg Prod.snd hpair)
        rw [hz, ht]⟩
  let eCod :
      ((Fin s ⊕ (Fin k × BitString m)) → BitString m) ≃
        ((Fin s → BitString m) × (Fin k → BitString m → BitString m)) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _))
  let φ : (Q → BitString m) → ((Fin s → BitString m) × (Fin k → BitString m → BitString m)) :=
    fun H ↦ (fun i ↦ H (d i), fun t z ↦ H (cat z (path t)))
  have hφ_eq : φ = fun H ↦ eCod (fun x ↦ H (eAll x)) := by
    funext H
    ext i
    · rfl
    · rfl
  have hmap :
      (uniformOfFintype (Q → BitString m)).map φ =
      uniformOfFintype
        ((Fin s → BitString m) × (Fin k → BitString m → BitString m)) := by
    have hcomp : φ = eCod ∘ (fun (H : Q → BitString m) x ↦ H (eAll x)) := hφ_eq
    rw [hcomp, ← PMF.map_comp, uniformOfFintype_pi_map_comp_embedding eAll,
      uniformOfFintype_map_equiv eCod]
  have hroot : ∀ (k' : ℕ) (H : Q → BitString m) (p : Fin k' → BitString m) (i : Fin s),
      merklePathRoot H cat (d i) (List.ofFn p) =
        iterFun (fun t z ↦ H (cat z (p t))) (H (d i)) := by
    intro k'
    induction k' with
    | zero =>
        intro H p i
        simp only [List.ofFn_zero, merklePathRoot_nil, iterFun]
    | succ k' ih =>
        intro H p i
        rw [List.ofFn_succ_last, merklePathRoot_append_singleton,
          ih H (fun t ↦ p t.castSucc) i]
        rfl
  have hev :
      (uniformOfFintype (Q → BitString m)).toOuterMeasure
        {H | Function.Injective (fun i ↦ merklePathRoot H cat (d i) (List.ofFn path))} =
      (uniformOfFintype
        ((Fin s → BitString m) × (Fin k → BitString m → BitString m))).toOuterMeasure
          {q | Function.Injective (fun i ↦ iterFun q.2 (q.1 i))} := by
    rw [← hmap, PMF.toOuterMeasure_map_apply]
    congr 1
    ext H
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ, hroot k H path]
  rw [hev, iterFun_injective_prob m s k]

/-- **Formula (1) under a single untagged uniform random oracle** (Section 4.1, lines 120–191):
if `cat` is injective, `d₁ ≠ d₂` are domain-separated from internal node pairs `cat z (path t)`,
and the sibling hashes `path : Fin k → BitString m` are pairwise distinct, then the exact root
collision probability equals `merkleCollisionProbStandard m k`. -/
theorem singleRandomOracle_merklePathRoot_collision_prob {Q : Type*} [Fintype Q] [DecidableEq Q]
    (m k : ℕ) (cat : BitString m → BitString m → Q)
    (hcat : Function.Injective (Function.uncurry cat))
    {d₁ d₂ : Q} (hne : d₁ ≠ d₂) (path : Fin k → BitString m) (hpath : Function.Injective path)
    (hsep₁ : ∀ (z : BitString m) (t : Fin k), d₁ ≠ cat z (path t))
    (hsep₂ : ∀ (z : BitString m) (t : Fin k), d₂ ≠ cat z (path t)) :
    ((uniformOfFintype (Q → BitString m)).toOuterMeasure
      {H | merklePathRoot H cat d₁ (List.ofFn path) =
        merklePathRoot H cat d₂ (List.ofFn path)}).toReal =
      merkleCollisionProbStandard m k := by
  have hsep : ∀ (i : Fin 2) (z : BitString m) (t : Fin k), pairEmb hne i ≠ cat z (path t) := by
    intro i z t
    fin_cases i
    · exact hsep₁ z t
    · exact hsep₂ z t
  have hcompl := toOuterMeasure_toReal_add_compl (uniformOfFintype (Q → BitString m))
    {H | Function.Injective (fun i ↦ merklePathRoot H cat (pairEmb hne i) (List.ofFn path))}
  change _ + ((uniformOfFintype (Q → BitString m)).toOuterMeasure
      {H | ¬ Function.Injective
        (fun i ↦ merklePathRoot H cat (pairEmb hne i) (List.ofFn path))}).toReal = 1
    at hcompl
  rw [singleRandomOracle_merklePathRoot_injective_prob m k 2 cat hcat (pairEmb hne) path hpath
    hsep, birthdayNoCollisionProb_two] at hcompl
  rw [set_eq_not_injective_pairEmb
      (fun (H : Q → BitString m) d ↦ merklePathRoot H cat d (List.ofFn path)) hne,
    merkleCollisionProbStandard_eq_one_sub_pow]
  linarith

/-- **Sharpness counterexample (Formalization Note)**: under a single untagged uniform random
oracle `H : Q → BitString 1` with injective pairing `cat` and domain-separated leaves `d₁ ≠ d₂`,
repeating a sibling hash (`path = [h₀, h₀]`, `m = 1`, `k = 2`) breaks cross-level independence:
the exact collision probability is `3 / 4`, whereas Formula (1) evaluates to `7 / 8`. -/
theorem singleRandomOracle_repeated_sibling_counterexample :
    let h₀ : BitString 1 := fun _ ↦ false
    let cat : BitString 1 → BitString 1 → Fin 2 ⊕ (BitString 1 × BitString 1) :=
      fun a b ↦ Sum.inr (a, b)
    ((uniformOfFintype ((Fin 2 ⊕ (BitString 1 × BitString 1)) → BitString 1)).toOuterMeasure
      {H | merklePathRoot H cat (Sum.inl 0) [h₀, h₀] =
        merklePathRoot H cat (Sum.inl 1) [h₀, h₀]}).toReal = 3 / 4 ∧
    merkleCollisionProbStandard 1 2 = 7 / 8 ∧
    (3 / 4 : ℝ) ≠ 7 / 8 := by
  classical
  dsimp only
  let h₀ : BitString 1 := fun _ ↦ false
  let cat : BitString 1 → BitString 1 → Fin 2 ⊕ (BitString 1 × BitString 1) :=
    fun a b ↦ Sum.inr (a, b)
  refine ⟨?_, ?_, by norm_num⟩
  · -- Restrict the single random oracle `H` to `{d₁, d₂}` and `{(z, h₀) | z : BitString 1}`.
    let eSub : (Fin 2 ⊕ BitString 1) ↪ (Fin 2 ⊕ (BitString 1 × BitString 1)) :=
      ⟨Sum.map id (fun z ↦ (z, h₀)), by
        rintro (i₁ | z₁) (i₂ | z₂) h <;> simp_all⟩
    let eCod : ((Fin 2 ⊕ BitString 1) → BitString 1) ≃
        ((Fin 2 → BitString 1) × (BitString 1 → BitString 1)) :=
      Equiv.sumArrowEquivProdArrow _ _ _
    let φ : ((Fin 2 ⊕ (BitString 1 × BitString 1)) → BitString 1) →
        ((Fin 2 → BitString 1) × (BitString 1 → BitString 1)) :=
      fun H ↦ (fun i ↦ H (Sum.inl i), fun z ↦ H (cat z h₀))
    have hmap :
        (uniformOfFintype ((Fin 2 ⊕ (BitString 1 × BitString 1)) → BitString 1)).map φ =
        uniformOfFintype ((Fin 2 → BitString 1) × (BitString 1 → BitString 1)) := by
      have hφ : φ = eCod ∘ (fun H x ↦ H (eSub x)) := rfl
      rw [hφ, ← PMF.map_comp, uniformOfFintype_pi_map_comp_embedding eSub,
        uniformOfFintype_map_equiv eCod]
    have hev :
        (uniformOfFintype ((Fin 2 ⊕ (BitString 1 × BitString 1)) → BitString 1)).toOuterMeasure
          {H | merklePathRoot H cat (Sum.inl 0) [h₀, h₀] =
            merklePathRoot H cat (Sum.inl 1) [h₀, h₀]} =
        (uniformOfFintype
          ((Fin 2 → BitString 1) × (BitString 1 → BitString 1))).toOuterMeasure
            {p | p.2 (p.2 (p.1 0)) = p.2 (p.2 (p.1 1))} := by
      rw [← hmap, PMF.toOuterMeasure_map_apply]
      congr 1
      ext H
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, merklePathRoot_pair, φ]
    rw [hev, toOuterMeasure_uniformOfFintype_toReal]
    simp only [Set.mem_ofPred_eq]
    have hcount :
        (Finset.univ.filter
          (fun p : (Fin 2 → BitString 1) × (BitString 1 → BitString 1) ↦
            p.2 (p.2 (p.1 0)) = p.2 (p.2 (p.1 1)))).card = 12 := by
      decide
    have hcard : Fintype.card ((Fin 2 → BitString 1) × (BitString 1 → BitString 1)) = 16 := by
      decide
    rw [hcount, hcard]
    norm_num
  · rw [merkleCollisionProbStandard_eq_one_sub_pow]
    norm_num

/-- Non-degenerate intended-domain witness (`m = 4, k = 3`, 4-bit hashes with 3 pairwise distinct
siblings and domain-separated leaves) showing all hypotheses of
`singleRandomOracle_merklePathRoot_collision_prob` hold simultaneously. -/
theorem singleRandomOracle_nonvacuity_witness :
    ∃ (cat : BitString 4 → BitString 4 → Fin 4 ⊕ (BitString 4 × BitString 4))
      (d₁ d₂ : Fin 4 ⊕ (BitString 4 × BitString 4))
      (path : Fin 3 → BitString 4),
      Function.Injective (Function.uncurry cat) ∧
      d₁ ≠ d₂ ∧
      Function.Injective path ∧
      (∀ (z : BitString 4) (t : Fin 3), d₁ ≠ cat z (path t)) ∧
      (∀ (z : BitString 4) (t : Fin 3), d₂ ≠ cat z (path t)) := by
  let path : Fin 3 → BitString 4 := fun t i ↦ (i : ℕ) = (t : ℕ)
  refine ⟨fun a b ↦ Sum.inr (a, b), Sum.inl 0, Sum.inl 1, path, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    exact Sum.inr.inj h
  · decide
  · intro t₁ t₂ h
    have hval : path t₁ ⟨t₁.val, by omega⟩ = path t₂ ⟨t₁.val, by omega⟩ := congrFun h _
    simp only [path, decide_eq_decide] at hval
    have : (t₁ : ℕ) = (t₂ : ℕ) := by simpa using hval
    exact Fin.ext this
  · intro z t h
    nomatch h
  · intro z t h
    nomatch h

end Papers.arxiv_2402_04367
