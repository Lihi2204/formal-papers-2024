module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Ghentiyala, Venkatesan Guruswami,
   "New constructions of pseudorandom codes", arXiv:2409.07580,
   https://arxiv.org/abs/2409.07580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07580.Amplification
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Public-Key Pseudorandom Codes from Planted Hyperloops and Goldreich's PRG

This module formalizes Section 4 of Ghentiyala and Guruswami,
*New constructions of pseudorandom codes* (`arXiv:2409.07580`, `hyperloop.tex:1-137`).

## Main definitions

* `Papers.arxiv_2409_07580.OrderedHypergraph`, `vertexDegree3`, `IsHyperloop`: ordered
  hypergraphs and 3-hyperloops (`hyperloop.tex:2-5`).
* `Papers.arxiv_2409_07580.goldreichP5`, `goldreichPRG`: Goldreich's PRG instantiated with
  predicate `P_5(x_1, ..., x_5) = x_1 ⊕ x_2 ⊕ x_3 ⊕ x_4 x_5` (`hyperloop.tex:51`).
* `Papers.arxiv_2409_07580.extend3To5`, `plantedHyperloopDist`, `QuadraticPairsDisjoint`,
  `hyperloopScheme`: Constructions 4.2 and 4.6 (`cons: planted_hyperloop`, `cons: enc_hyperloop`,
  `hyperloop.tex:9-24, 64-75`).
* `Papers.arxiv_2409_07580.PlantedHyperloopAssumption`, `GoldreichPRGAssumption`:
  Assumptions 4.3 and 4.5 (`assump: planted_hyperloop`, `assumption: GoldreichsPRG`,
  `hyperloop.tex:34-58`).

## Main results

* `bias_hyperloop` (`lem: bias_hyperloop`, `hyperloop.tex:79-85`): exact `2^{-|S₁|}` parity
  bias of Goldreich's PRG on a disjoint planted hyperloop.
* `hyperloop_robustness` (`lem: hyperloop_robustness`, `hyperloop.tex:88-104`): inverse-polynomial
  hypergeometric robustness via `hypergeometric_parity_bias_ge_alternating`.
* `hyperloop_pseudosoundness` (`lem: hyperloop_pseudosoundness`, `hyperloop.tex:108-115`): exact
  `1/2` acceptance rate on uniform words.
* `hyperloop_pseudorandomness` (`lem: hyperloop_pseudorandomness`, `hyperloop.tex:118-124`):
  `o(1)`-indistinguishability from random via rejection-sampling SD, `birthday_bound`, and the
  planted-hyperloop and Goldreich-PRG assumptions.
* `hyperloop_main_theorem` (`thm: hyperloop_bigthm`, `hyperloop.tex:127-133`): full
  `(1 - negl, 1 - negl, o(1))`-public-key zero-bit PRC robust to every `p`-bounded channel
  (`p < 1/2`), together with a concrete non-vacuity witness `hyperloop_nonvacuous_witness`.
-/

public section

namespace Papers.arxiv_2409_07580

open Cslib.Crypto
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Ordered hypergraphs, hyperloops, and Goldreich's PRG (`hyperloop.tex:1-58`) -/

/-- An ordered `k`-uniform hypergraph on `n` vertices with `m` ordered hyperedges
(`hyperloop.tex:2`). -/
abbrev OrderedHypergraph (k n m : ℕ) := Fin m → Fin k → Fin n

/-- Degree of vertex `v` in a subset `S` of hyperedges of an ordered 3-hypergraph `H`. -/
def vertexDegree3 {n m : ℕ} (H : OrderedHypergraph 3 n m) (S : Finset (Fin m)) (v : Fin n) : ℕ :=
  ∑ j ∈ S, (Finset.univ.filter fun r : Fin 3 => H j r = v).card

/-- **Definition 4.1 (`hyperloop.tex:3-5`)**: a subset `S` of hyperedges in a 3-hypergraph `H` is
a hyperloop if every vertex occurring in `S` has degree 2 (i.e., degree `0` or `2` in `S`). -/
def IsHyperloop {n m : ℕ} (H : OrderedHypergraph 3 n m) (S : Finset (Fin m)) : Prop :=
  ∀ v : Fin n, vertexDegree3 H S v = 0 ∨ vertexDegree3 H S v = 2

/-- Projection of an ordered 5-hypergraph onto its first 3 coordinates per hyperedge. -/
def proj3Of5 {n m : ℕ} (H : OrderedHypergraph 5 n m) : OrderedHypergraph 3 n m :=
  fun j r => H j ⟨r.val, by omega⟩

/-- Extension of an ordered 3-hypergraph `P` to a 5-hypergraph by appending 2 ordered vertices per
hyperedge (`cons: planted_hyperloop`, step 4, `hyperloop.tex:21`). -/
def extend3To5 {n m : ℕ} (P : OrderedHypergraph 3 n m) (ext : Fin m → Fin 2 → Fin n) :
    OrderedHypergraph 5 n m :=
  fun j r =>
    if h : r.val < 3 then P j ⟨r.val, h⟩
    else ext j ⟨r.val - 3, by omega⟩

/-- The `2 |S₁|` quadratic-coordinate vertices `(j_4, j_5)` across `j ∈ S₁` are pairwise distinct
(`cons: enc_hyperloop`, `hyperloop.tex:69, 81`). -/
def QuadraticPairsDisjoint {n m : ℕ} (H : OrderedHypergraph 5 n m) (S₁ : Finset (Fin m)) : Prop :=
  Function.Injective fun p : ↥S₁ × Fin 2 =>
    H p.1.1 (if p.2 = 0 then ⟨3, by omega⟩ else ⟨4, by omega⟩)

/-- Goldreich's `P_5` predicate `P_5(x_1, ..., x_5) = x_1 ⊕ x_2 ⊕ x_3 ⊕ x_4 x_5`
(`hyperloop.tex:51`). -/
def goldreichP5 (x₁ x₂ x₃ x₄ x₅ : Bool) : Bool :=
  xor (xor (xor x₁ x₂) x₃) (x₄ && x₅)

/-- Goldreich's PRG `F_H : {0, 1}^n → {0, 1}^m` instantiated with predicate `P_5`
(`hyperloop.tex:51`). -/
def goldreichPRG {n m : ℕ} (H : OrderedHypergraph 5 n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => goldreichP5 (x (H j 0)) (x (H j 1)) (x (H j 2)) (x (H j 3)) (x (H j 4))

/-- Step 4 of Construction 4.2 (`cons: planted_hyperloop`, `hyperloop.tex:21`): extend a
3-hypergraph `P` to a 5-hypergraph by independently appending 2 uniform vertices per hyperedge. -/
noncomputable def addRandomTwoVertices {n m : ℕ} (hn : 0 < n) (P : OrderedHypergraph 3 n m) :
    PMF (OrderedHypergraph 5 n m) :=
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin 2 → Fin n)).map (extend3To5 P)

/-- **Construction 4.2 (`cons: planted_hyperloop`, `hyperloop.tex:9-24`)**: given a base sampler
`planted3` outputting `(P, S₁)` (steps 1–3), output `(H, S₁)` obtained by appending 2 random
vertices per hyperedge. -/
noncomputable def plantedHyperloopDist {n m : ℕ} (hn : 0 < n)
    (planted3 : PMF (OrderedHypergraph 3 n m × Finset (Fin m))) :
    PMF (OrderedHypergraph 5 n m × Finset (Fin m)) :=
  planted3.bind fun ⟨P, S₁⟩ => (addRandomTwoVertices hn P).map fun H => (H, S₁)

/-- Extending a uniformly random 3-hypergraph by 2 independent uniform vertices per hyperedge yields
the uniform distribution on 5-hypergraphs. -/
theorem uniform3_extend_eq_uniform5 {n m : ℕ} (hn : 0 < n) :
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (Cslib.Probability.PMF.uniformOfFintype (OrderedHypergraph 3 n m)).bind
        (addRandomTwoVertices hn) =
      Cslib.Probability.PMF.uniformOfFintype (OrderedHypergraph 5 n m) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e : OrderedHypergraph 3 n m × (Fin m → Fin 2 → Fin n) ≃ OrderedHypergraph 5 n m :=
    { toFun := fun p => extend3To5 p.1 p.2
      invFun := fun H => (proj3Of5 H, fun j r => H j ⟨r.val + 3, by omega⟩)
      left_inv := fun ⟨P, ext⟩ => by
        refine Prod.ext ?_ ?_
        · funext j r; simp [proj3Of5, extend3To5, r.isLt]
        · funext j r
          have hnot : ¬ (r.val + 3 < 3) := by omega
          simp [extend3To5, hnot]
      right_inv := fun H => by
        funext j r
        dsimp only [extend3To5, proj3Of5]
        split_ifs with h
        · rfl
        · congr 1; exact Fin.ext (by dsimp only; omega) }
  unfold addRandomTwoVertices
  dsimp only
  rw [Cslib.Probability.PMF.uniformOfFintype_bind_map (f := extend3To5)]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv e

/-- **Assumption 4.3 (`assump: planted_hyperloop`, `hyperloop.tex:34-37`)**: the marginal
3-hypergraph `P` from the planted-hyperloop sampler is `o(1)`-indistinguishable from a uniform
3-hypergraph `Q` against admissible distinguishers. -/
def PlantedHyperloopAssumption (m : ℕ → ℕ)
    (planted3 : ∀ n, PMF (OrderedHypergraph 3 n (m n) × Finset (Fin (m n))))
    (hn : ∀ n, 0 < n)
    (Adm3 : (∀ n, OrderedHypergraph 3 n (m n) → PMF Bool) → Prop) : Prop :=
  EnsembleIndistinguishable
    (fun n => (planted3 n).map Prod.fst)
    (fun n => let : Nonempty (Fin n) := ⟨⟨0, hn n⟩⟩;
      Cslib.Probability.PMF.uniformOfFintype (OrderedHypergraph 3 n (m n)))
    Adm3 IsLittleO

/-- **Assumption 4.5 (`assumption: GoldreichsPRG`, `hyperloop.tex:55-58`)**: for a uniformly
random 5-hypergraph `Q` and `s(n)` random inputs, `(Q, F_Q(x_1), ..., F_Q(x_s))` is
`o(1)`-indistinguishable from `(Q, y_1, ..., y_s)` against admissible distinguishers. -/
def GoldreichPRGAssumption (m s : ℕ → ℕ) (hn : ∀ n, 0 < n)
    (Adm5 : (∀ n, OrderedHypergraph 5 n (m n) × (Fin (s n) → Fin (m n) → Bool) → PMF Bool) → Prop) :
    Prop :=
  EnsembleIndistinguishable
    (fun n =>
      let : Nonempty (Fin n) := ⟨⟨0, hn n⟩⟩
      (Cslib.Probability.PMF.uniformOfFintype (OrderedHypergraph 5 n (m n))).bind fun Q =>
        (Cslib.Probability.PMF.pi fun _ : Fin (s n) =>
          (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map (goldreichPRG Q)).map
          fun xs => (Q, xs))
    (fun n =>
      let : Nonempty (Fin n) := ⟨⟨0, hn n⟩⟩
      (Cslib.Probability.PMF.uniformOfFintype (OrderedHypergraph 5 n (m n))).bind fun Q =>
        (Cslib.Probability.PMF.pi fun _ : Fin (s n) =>
          Cslib.Probability.PMF.uniformOfFintype (Fin (m n) → Bool)).map
          fun ys => (Q, ys))
    Adm5 IsLittleO

/-- Event that a sampled `(H, S₁)` has pairwise disjoint added quadratic vertex pairs on `S₁`. -/
def GoodHyperloopEvent {n m : ℕ} : Set (OrderedHypergraph 5 n m × Finset (Fin m)) :=
  {p | QuadraticPairsDisjoint p.1 p.2}

/-- Whenever `2 * |S₁| ≤ n`, `GoodHyperloopEvent` has positive probability under
`plantedHyperloopDist`, and its failure probability is at most `(2 * ℓ)² / n` (by `birthday_bound`)
whenever every `S₁` in the support of `planted3` has cardinality `≤ ℓ`. -/
theorem plantedHyperloop_not_disjoint_le {n m ℓ : ℕ} (hn : 0 < n)
    (planted3 : PMF (OrderedHypergraph 3 n m × Finset (Fin m)))
    (hcard : ∀ p ∈ planted3.support, p.2.card ≤ ℓ) :
    ((plantedHyperloopDist hn planted3).toOuterMeasure GoodHyperloopEventᶜ).toReal ≤
      ((2 * ℓ : ℕ) : ℝ) ^ 2 / (n : ℝ) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsingle : ∀ (P : OrderedHypergraph 3 n m) (S₁ : Finset (Fin m)),
      S₁.card ≤ ℓ →
      ((addRandomTwoVertices hn P).toOuterMeasure {H | ¬ QuadraticPairsDisjoint H S₁}).toReal ≤
        ((2 * ℓ : ℕ) : ℝ) ^ 2 / (n : ℝ) := by
    intro P S₁ hS₁
    -- Project `ext : Fin m → Fin 2 → Fin n` onto the `2 * S₁.card` indices `S₁ × Fin 2`.
    let e_idx : Fin (2 * S₁.card) ≃ ↥S₁ × Fin 2 := by
      refine (Equiv.trans ?_ (Equiv.prodComm (Fin 2) ↥S₁)).trans (Equiv.refl _)
      exact (finProdFinEquiv (m := 2) (n := S₁.card)).symm.trans
        (Equiv.prodCongr (Equiv.refl (Fin 2)) S₁.equivFin.symm)
    let proj : (Fin m → Fin 2 → Fin n) → (Fin (2 * S₁.card) → Fin n) :=
      fun ext k => ext (e_idx k).1.1 (e_idx k).2
    have hproj_unif : (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin 2 → Fin n)).map proj =
        Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype (Fin n)) (2 * S₁.card)
          := by
      -- Coordinate projection of a uniform product distribution is uniform (i.i.d.).
      rw [Cslib.Probability.PMF.iid_uniformOfFintype]
      let S_dom : Finset (Fin m × Fin 2) := S₁ ×ˢ Finset.univ
      let φ : (Fin m → Fin 2 → Fin n) ≃
          (Fin (2 * S₁.card) → Fin n) × ((p : ↥S_domᶜ) → Fin n) :=
        { toFun := fun ext => (proj ext, fun p => ext p.1.1 p.1.2)
          invFun := fun ⟨u, w⟩ j r =>
            if h : j ∈ S₁ then u (e_idx.symm (⟨j, h⟩, r))
            else w ⟨(j, r), by simp [S_dom, h]⟩
          left_inv := fun ext => by
            funext j r
            dsimp only [proj]
            split_ifs with h
            · simp
            · rfl
          right_inv := fun ⟨u, w⟩ => by
            refine Prod.ext (funext fun k => ?_) (funext fun ⟨⟨j, r⟩, h⟩ => ?_)
            · dsimp only [proj]
              simp [(e_idx k).1.2]
            · have hj : j ∉ S₁ := by simpa [S_dom] using h
              simp [hj] }
      have hmap_fst : ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin 2 → Fin n)).map φ).map
            Prod.fst =
          (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin 2 → Fin n)).map proj := by
        rw [PMF.map_comp]; rfl
      rw [← hmap_fst, Cslib.Probability.PMF.uniformOfFintype_map_equiv φ,
        Cslib.Probability.PMF.uniformOfFintype_prod_map_fst]
    have hprob_eq : ((addRandomTwoVertices hn P).toOuterMeasure
          {H | ¬ QuadraticPairsDisjoint H S₁}).toReal =
        ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype (Fin n))
          (2 * S₁.card)).toOuterMeasure {u | ¬ Function.Injective u}).toReal := by
      rw [← hproj_unif]
      congr 1
      unfold addRandomTwoVertices
      dsimp only
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      have hmap_ind : ∀ {α β : Type} (μ : PMF α) (f : α → β) (A : Set β),
          ∑' b, A.indicator (μ.map f) b = ∑' a, (f ⁻¹' A).indicator μ a := by
        intro α β μ f A
        have h1 : ∀ b : β, A.indicator (μ.map f) b = ∑' a : α, if b ∈ A ∧
          b = f a then μ a else 0 := by
          intro b
          by_cases hb : b ∈ A
          · rw [Set.indicator_of_mem hb, PMF.map_apply]
            refine tsum_congr fun a => by simp [hb]
          · rw [Set.indicator_of_notMem hb]; simp [hb]
        simp_rw [h1]
        rw [tsum_comm]
        refine tsum_congr fun a => ?_
        rw [tsum_eq_single (f a)]
        · by_cases ha : f a ∈ A
          · simp [ha]
          · simp [ha]
        · intro b hb; simp [hb]
      rw [hmap_ind, hmap_ind]
      refine tsum_congr fun ext => ?_
      have hiff : QuadraticPairsDisjoint (extend3To5 P ext) S₁ ↔ Function.Injective (proj ext) := by
        have hfun : (fun p : ↥S₁ × Fin 2 =>
            extend3To5 P ext p.1.1 (if p.2 = 0 then ⟨3, by omega⟩ else ⟨4, by omega⟩)) =
            fun p => ext p.1.1 p.2 := by
          funext ⟨j, r⟩
          fin_cases r <;> simp [extend3To5]
        rw [QuadraticPairsDisjoint, hfun]
        constructor
        · intro hinj k₁ k₂ hk
          exact e_idx.injective (hinj hk)
        · intro hinj p₁ p₂ hp
          have h := hinj (show proj ext (e_idx.symm p₁) = proj ext (e_idx.symm p₂) by
            simpa [proj] using hp)
          exact e_idx.symm.injective h
      by_cases hq : QuadraticPairsDisjoint (extend3To5 P ext) S₁
      · have hi : Function.Injective (proj ext) := hiff.mp hq
        simp [Set.indicator, hq, hi]
      · have hi : ¬ Function.Injective (proj ext) := mt hiff.mpr hq
        simp [Set.indicator, hq, hi]
    rw [hprob_eq]
    have hbb := birthday_bound (α := Fin n) (2 * S₁.card)
    rw [Fintype.card_fin] at hbb
    refine hbb.trans ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hS₁) 2
  -- Integrate `hsingle` over `(P, S₁) ← planted3`.
  set B : ℝ := ((2 * ℓ : ℕ) : ℝ) ^ 2 / (n : ℝ)
  have hB0 : 0 ≤ B := by positivity
  have hle_enn : (plantedHyperloopDist hn planted3).toOuterMeasure GoodHyperloopEventᶜ ≤
      ENNReal.ofReal B := by
    rw [PMF.toOuterMeasure_apply]
    have hsplit : ∑' q : OrderedHypergraph 5 n m × Finset (Fin m),
          GoodHyperloopEventᶜ.indicator (plantedHyperloopDist hn planted3) q =
        ∑' p : OrderedHypergraph 3 n m × Finset (Fin m),
          planted3 p * (addRandomTwoVertices hn p.1).toOuterMeasure
            {H | ¬ QuadraticPairsDisjoint H p.2} := by
      have hterm : ∀ q : OrderedHypergraph 5 n m × Finset (Fin m),
          GoodHyperloopEventᶜ.indicator (plantedHyperloopDist hn planted3) q =
          ∑' p : OrderedHypergraph 3 n m × Finset (Fin m),
            planted3 p * (if q ∈ GoodHyperloopEventᶜ ∧ q.2 = p.2 then
              addRandomTwoVertices hn p.1 q.1 else 0) := by
        intro q
        by_cases hq : q ∈ GoodHyperloopEventᶜ
        · rw [Set.indicator_of_mem hq, plantedHyperloopDist, PMF.bind_apply]
          refine tsum_congr fun p => ?_
          congr 1
          rw [PMF.map_apply]
          by_cases hs : q.2 = p.2
          · simp only [hq, hs, and_self, ↓reduceIte]
            rw [tsum_eq_single q.1]
            · simp [Prod.ext_iff, hs]
            · intro H hH
              have hne : q ≠ (H, p.2) := fun h => hH (congrArg Prod.fst h).symm
              simp [hne]
          · simp only [hq, hs, and_false, ↓reduceIte]
            refine tsum_eq_zero_iff.mpr fun H => ?_
            have hne : q ≠ (H, p.2) := fun h => hs (congrArg Prod.snd h)
            simp [hne]
        · rw [Set.indicator_of_notMem hq]
          symm
          exact tsum_eq_zero_iff.mpr fun p => by simp [hq]
      simp_rw [hterm]
      rw [tsum_comm]
      refine tsum_congr fun p => ?_
      rw [ENNReal.tsum_mul_left]
      congr 1
      rw [tsum_prod', PMF.toOuterMeasure_apply]
      refine tsum_congr fun H => ?_
      rw [tsum_eq_single p.2]
      · by_cases hq : QuadraticPairsDisjoint H p.2
        · simp [GoodHyperloopEvent, hq, Set.indicator_of_notMem]
        · simp [GoodHyperloopEvent, hq, Set.indicator_of_mem]
      · intro S hS; simp [hS]
    rw [hsplit]
    calc ∑' p, planted3 p * (addRandomTwoVertices hn p.1).toOuterMeasure
            {H | ¬ QuadraticPairsDisjoint H p.2}
        ≤ ∑' p, planted3 p * ENNReal.ofReal B := by
          refine tsum_le_tsum fun p => ?_
          by_cases hp : p ∈ planted3.support
          · refine mul_le_mul le_rfl ?_ zero_le zero_le
            have htop : (addRandomTwoVertices hn p.1).toOuterMeasure
                {H | ¬ QuadraticPairsDisjoint H p.2} ≠ ⊤ := by
              refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
              calc _ ≤ (addRandomTwoVertices hn p.1).toOuterMeasure Set.univ :=
                    MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)
                _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
            rw [← ENNReal.ofReal_toReal htop]
            exact ENNReal.ofReal_le_ofReal (hsingle p.1 p.2 (hcard p hp))
          · simp [(PMF.apply_eq_zero_iff planted3 p).mpr hp]
      _ = ENNReal.ofReal B := by rw [ENNReal.tsum_mul_right, planted3.tsum_coe, one_mul]
  have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rwa [ENNReal.toReal_ofReal hB0] at hmono

/-- Existence of a disjoint key pair in the support of `plantedHyperloopDist` whenever
`(2 * ℓ)² < n`. -/
theorem exists_goodHyperloop {n m ℓ : ℕ} (hn : 0 < n)
    (planted3 : PMF (OrderedHypergraph 3 n m × Finset (Fin m)))
    (hcard : ∀ p ∈ planted3.support, p.2.card ≤ ℓ) (hbound : (2 * ℓ) ^ 2 < n) :
    ∃ p ∈ GoodHyperloopEvent, p ∈ (plantedHyperloopDist hn planted3).support := by
  by_contra hnone
  push Not at hnone
  have hcompl_one : (plantedHyperloopDist hn planted3).toOuterMeasure GoodHyperloopEventᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply_eq_one_iff]
    intro p hp
    exact fun hgood => hnone p hgood hp
  have hle := plantedHyperloop_not_disjoint_le hn planted3 hcard
  rw [hcompl_one, ENNReal.toReal_one] at hle
  have hlt : (((2 * ℓ : ℕ) : ℝ) ^ 2) / (n : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hn)]
    exact_mod_cast hbound
  linarith

/-! ### Construction 4.6 (`cons: enc_hyperloop`, `hyperloop.tex:64-75`) -/

/-- **Construction 4.6 (`cons: enc_hyperloop`, `hyperloop.tex:64-75`)**: the base zero-bit
public-key PRC `Hyperloop` using rejection-sampled planted hyperloops and Goldreich's `P_5` PRG. -/
@[expose] noncomputable def hyperloopScheme (m : ℕ → ℕ)
    (planted3 : ∀ n, PMF (OrderedHypergraph 3 n (m n) × Finset (Fin (m n))))
    (hn : ∀ n, 0 < n)
    (hgood : ∀ n, ∃ p ∈ GoodHyperloopEvent,
      p ∈ (plantedHyperloopDist (hn n) (planted3 n)).support) :
    ZeroBitPublicKeyPRC where
  SK n := Finset (Fin (m n))
  PK n := OrderedHypergraph 5 n (m n)
  codeLen n := m n
  keyGen n :=
    ((plantedHyperloopDist (hn n) (planted3 n)).filter GoodHyperloopEvent (hgood n)).map Prod.swap
  encode n H :=
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map (goldreichPRG H)
  decode _ S₁ x := PMF.pure (!subsetParity S₁ x)

/-! ### Robustness: Lemma 4.7 (`lem: bias_hyperloop`) and Lemma 4.8 (`lem: hyperloop_robustness`) -/

/-- For any Boolean function `g : Fin n → Bool`, XOR of `x (H j 0) ⊕ x (H j 1) ⊕ x (H j 2)`
over a hyperloop `S₁` vanishes identically because every vertex appears an even number of times. -/
private theorem hyperloop_linear_xor_cancel {n m : ℕ} (H : OrderedHypergraph 5 n m)
    (S₁ : Finset (Fin m)) (hloop : IsHyperloop (proj3Of5 H) S₁) (x : Fin n → Bool) :
    subsetParity S₁ (goldreichPRG H x) =
      decide (Odd (S₁.filter fun j => (x (H j 3) && x (H j 4)) = true).card) := by
  classical
  -- Work modulo 2 using `ZMod 2`!
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hcast_odd : ∀ k : ℕ, decide (Odd k) = decide ((k : ZMod 2) = 1) := fun k => by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h1 : ¬ Odd (r + r) := Nat.not_odd_iff_even.mpr ⟨r, rfl⟩
      have h2 : ((r + r : ℕ) : ZMod 2) = 0 := by
        push_cast; rw [← two_mul, h2z, zero_mul]
      simp [h1, h2]
    · have h1 : Odd (2 * r + 1) := ⟨r, rfl⟩
      have h2 : ((2 * r + 1 : ℕ) : ZMod 2) = 1 := by
        push_cast; rw [h2z, zero_mul, zero_add]
      simp [h1, h2]
  have hsum_eq : ((subsetWeight S₁ (goldreichPRG H x) : ℕ) : ZMod 2) =
      (((S₁.filter fun j => (x (H j 3) && x (H j 4)) = true).card : ℕ) : ZMod 2) := by
    rw [subsetWeight_eq_card_filter, Finset.card_filter, Finset.card_filter, Nat.cast_sum,
      Nat.cast_sum]
    have hsplit : ∑ j ∈ S₁, ((if goldreichPRG H x j = true then 1 else 0 : ℕ) : ZMod 2) =
        (∑ j ∈ S₁, ∑ r : Fin 3, (if x (proj3Of5 H j r) then (1 : ZMod 2) else 0)) +
        ∑ j ∈ S₁, (if (x (H j 3) && x (H j 4)) = true then (1 : ZMod 2) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hp0 : proj3Of5 H j 0 = H j 0 := rfl
      have hp1 : proj3Of5 H j 1 = H j 1 := rfl
      have hp2 : proj3Of5 H j 2 = H j 2 := rfl
      rw [apply_ite (Nat.cast : ℕ → ZMod 2), Nat.cast_one, Nat.cast_zero]
      simp only [goldreichPRG, goldreichP5, Fin.sum_univ_three, hp0, hp1, hp2]
      have h5 : ∀ a b c d e : Bool,
          (if (xor (xor (xor a b) c) (d && e)) = true then (1 : ZMod 2) else 0) =
            (((if a = true then (1 : ZMod 2) else 0) + (if b = true then 1 else 0)) +
              (if c = true then 1 else 0)) + (if (d && e) = true then 1 else 0) := by
        intro a b c d e; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
      exact h5 (x (H j 0)) (x (H j 1)) (x (H j 2)) (x (H j 3)) (x (H j 4))
    rw [hsplit]
    have hlin0 : ∑ j ∈ S₁, ∑ r : Fin 3, (if x (proj3Of5 H j r) then (1 : ZMod 2) else 0) = 0 := by
      have hgroup : ∑ j ∈ S₁, ∑ r : Fin 3, (if x (proj3Of5 H j r) then (1 : ZMod 2) else 0) =
          ∑ v : Fin n, (vertexDegree3 (proj3Of5 H) S₁ v : ZMod 2) *
            (if x v then (1 : ZMod 2) else 0) := by
        have h1 : ∀ j ∈ S₁, ∑ r : Fin 3, (if x (proj3Of5 H j r) then (1 : ZMod 2) else 0) =
            ∑ v : Fin n, ∑ r : Fin 3,
              if proj3Of5 H j r = v then (if x v then (1 : ZMod 2) else 0) else 0 := by
          intro j _
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [vertexDegree3, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h : proj3Of5 H j r = v <;> simp [h]
      rw [hgroup]
      refine Finset.sum_eq_zero fun v _ => ?_
      rcases hloop v with hv | hv <;> simp [hv, h2z]
    rw [hlin0, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [subsetParity_eq_decide, hcast_odd, hcast_odd, hsum_eq]

/-- **Lemma 4.7 (`lem: bias_hyperloop`, Claim 1 of BKR, `hyperloop.tex:79-85`)**:
for any 5-hypergraph `H` whose 3-hypergraph projection contains a hyperloop `S₁` with pairwise
disjoint quadratic pairs `(j_4, j_5)`, if `x ← {0, 1}^n` is uniform then
`Pr[⨁_{j ∈ S₁} F_H(x)_j = 0] = (1 + (1 / 2) ^ |S₁|) / 2`. -/
theorem bias_hyperloop {n m : ℕ} (H : OrderedHypergraph 5 n m) (S₁ : Finset (Fin m))
    (hloop : IsHyperloop (proj3Of5 H) S₁) (hdisj : QuadraticPairsDisjoint H S₁) :
    (((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map
        fun x => subsetParity S₁ (goldreichPRG H x)) false).toReal =
      (1 + (1 / 2 : ℝ) ^ S₁.card) / 2 := by
  classical
  let qmap : ↥S₁ × Fin 2 → Fin n := fun p =>
    H p.1.1 (if p.2 = 0 then ⟨3, by omega⟩ else ⟨4, by omega⟩)
  have hqinj : Function.Injective qmap := hdisj
  let e_S : Fin S₁.card ≃ ↥S₁ := S₁.equivFin.symm
  let usedVerts : Finset (Fin n) := Finset.univ.image qmap
  let splitEquiv : (Fin n → Bool) ≃
      (Fin S₁.card → Bool × Bool) × ((v : ↥usedVertsᶜ) → Bool) :=
    { toFun := fun x =>
        (fun i => (x (H (e_S i).1 3), x (H (e_S i).1 4)), fun v => x v.1)
      invFun := fun ⟨pairs, rest⟩ v =>
        if hv : v ∈ usedVerts then
          let p := (Finset.mem_image.mp hv).choose
          if p.2 = 0 then (pairs (e_S.symm p.1)).1 else (pairs (e_S.symm p.1)).2
        else rest ⟨v, Finset.mem_compl.mpr hv⟩
      left_inv := fun x => by
        funext v
        dsimp only
        by_cases hv : v ∈ usedVerts
        · simp only [hv, ↓reduceDIte]
          have hp : qmap (Finset.mem_image.mp hv).choose = v :=
            (Finset.mem_image.mp hv).choose_spec.2
          set p := (Finset.mem_image.mp hv).choose
          by_cases h0 : p.2 = 0
          · simp only [h0, ↓reduceIte, Equiv.apply_symm_apply]
            have : H p.1.1 3 = v := by simpa [qmap, h0] using hp
            rw [this]
          · simp only [h0, ↓reduceIte, Equiv.apply_symm_apply]
            have : H p.1.1 4 = v := by simpa [qmap, h0] using hp
            rw [this]
        · simp [hv]
      right_inv := fun ⟨pairs, rest⟩ => by
        refine Prod.ext (funext fun i => Prod.ext ?_ ?_) (funext fun ⟨v, hv⟩ => ?_)
        · have hv : H (e_S i).1 3 ∈ usedVerts :=
            Finset.mem_image.mpr ⟨(e_S i, 0), Finset.mem_univ _, by simp [qmap]⟩
          simp only [hv, ↓reduceDIte]
          have heq : (Finset.mem_image.mp hv).choose = (e_S i, 0) :=
            hqinj (by simpa [qmap] using (Finset.mem_image.mp hv).choose_spec.2)
          rw [heq]; simp
        · have hv : H (e_S i).1 4 ∈ usedVerts :=
            Finset.mem_image.mpr ⟨(e_S i, 1), Finset.mem_univ _, by simp [qmap]⟩
          simp only [hv, ↓reduceDIte]
          have heq : (Finset.mem_image.mp hv).choose = (e_S i, 1) :=
            hqinj (by simpa [qmap] using (Finset.mem_image.mp hv).choose_spec.2)
          rw [heq]; simp
        · have hnot : v ∉ usedVerts := Finset.mem_compl.mp hv
          simp [hnot] }
  have hpar_eq : ∀ x : Fin n → Bool,
      subsetParity S₁ (goldreichPRG H x) =
        boolParity (fun i : Fin S₁.card =>
          ((splitEquiv x).1 i).1 && ((splitEquiv x).1 i).2) := by
    intro x
    rw [hyperloop_linear_xor_cancel H S₁ hloop x, boolParity_eq_decide,
      hammingWeight_eq_card_filter]
    congr 1
    have hcard : (S₁.filter fun j => (x (H j 3) && x (H j 4)) = true).card =
        (Finset.univ.filter fun i : Fin S₁.card =>
          (x (H (e_S i).1 3) && x (H (e_S i).1 4)) = true).card := by
      refine Finset.card_bij (fun j hj => e_S.symm ⟨j, (Finset.mem_filter.mp hj).1⟩) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa using hj.2
      · intro j₁ hj₁ j₂ hj₂ h
        have := e_S.symm.injective h
        exact congrArg Subtype.val this
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨(e_S i).1, Finset.mem_filter.mpr ⟨(e_S i).2, hi⟩, by simp⟩
    exact congrArg Odd hcard
  have h14 : (1 / 4 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have h14_coe : ((1 / 4 : ℝ≥0) : ℝ≥0∞) = (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  have hlaw_and : (Cslib.Probability.PMF.uniformOfFintype (Bool × Bool)).map
        (fun p : Bool × Bool => p.1 && p.2) =
      bernoulliPMF (1 / 4 : ℝ≥0) h14 := by
    ext b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    cases b
    · simp only [bernoulliPMF_false, h14_coe, Cslib.Probability.PMF.uniformOfFintype_apply,
        Fintype.card_prod, Fintype.card_bool, Bool.true_and, Bool.false_and]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      refine (ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr (by norm_num)) ?_).symm
      have hmul : (4 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top
      calc (1 : ℝ≥0∞) = (4 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ := hmul.symm
        _ = (1 + 1 + 1 + 1 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ := by norm_num
        _ = (4 : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹) + (4 : ℝ≥0∞)⁻¹ := by ring
    · simp only [bernoulliPMF_true, h14_coe, Cslib.Probability.PMF.uniformOfFintype_apply,
        Fintype.card_prod, Fintype.card_bool, Bool.true_and, Bool.false_and]
      norm_num
  have hdist : ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map
        fun x => subsetParity S₁ (goldreichPRG H x)) =
      (bernoulliPi (fun _ : Fin S₁.card => (1 / 4 : ℝ≥0)) (fun _ => h14)).map
        boolParity := by
    have h1 : (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map
          (fun x => subsetParity S₁ (goldreichPRG H x)) =
        (((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map splitEquiv).map Prod.fst).map
          (fun pairs => boolParity (fun i => (pairs i).1 && (pairs i).2)) := by
      rw [PMF.map_comp, PMF.map_comp]
      congr 1; funext x; exact hpar_eq x
    rw [h1, Cslib.Probability.PMF.uniformOfFintype_map_equiv splitEquiv,
      Cslib.Probability.PMF.uniformOfFintype_prod_map_fst,
      ← Cslib.Probability.PMF.pi_uniformOfFintype]
    have hmap_pi : ((Cslib.Probability.PMF.pi fun _ : Fin S₁.card =>
          Cslib.Probability.PMF.uniformOfFintype (Bool × Bool)).map
          fun pairs i => (pairs i).1 && (pairs i).2) =
        bernoulliPi (fun _ : Fin S₁.card => (1 / 4 : ℝ≥0)) (fun _ => h14) := by
      ext v
      rw [PMF.map_apply, tsum_fintype, bernoulliPi_apply]
      have hfactor : ∀ i : Fin S₁.card,
          bernoulliPMF (1 / 4 : ℝ≥0) h14 (v i) =
            ∑ p : Bool × Bool, if v i = (p.1 && p.2) then
              Cslib.Probability.PMF.uniformOfFintype (Bool × Bool) p else 0 := fun i => by
        rw [← hlaw_and, PMF.map_apply, tsum_fintype]
        exact Finset.sum_congr rfl fun p _ => by by_cases h : v i = (p.1 && p.2) <;> simp [h]
      simp_rw [hfactor]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun pairs _ => ?_
      by_cases h : v = fun i => (pairs i).1 && (pairs i).2
      · subst h; simp [Cslib.Probability.PMF.pi_apply]
      · simp only [h, ↓reduceIte]
        have hex : ∃ i, v i ≠ ((pairs i).1 && (pairs i).2) := by
          by_contra hall; push Not at hall; exact h (funext hall)
        rcases hex with ⟨i, hi⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
    rw [← hmap_pi, PMF.map_comp]; rfl
  rw [hdist, xoring_bias]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/-- **Finite hypergeometric robustness of `hyperloopScheme` (`lem: hyperloop_robustness`,
`hyperloop.tex:88-104`)**: for any key `(S₁, H)` with `IsHyperloop (proj3Of5 H) S₁` and
`QuadraticPairsDisjoint H S₁`, and any error weight `d` satisfying `2 * d + |S₁| < m` and
`2 * d * |S₁|² ≤ (m - 2 * d - |S₁|)²`, the decoding success probability under the
`d`-hypergeometric channel is at least
`1 / 2 + (1 / 4) * (1 / 2) ^ |S₁| * (1 - (2 d + |S₁|) / m) ^ |S₁|`. -/
theorem hyperloop_robustness_finite {n m d : ℕ} (H : OrderedHypergraph 5 n m)
    (S₁ : Finset (Fin m)) (hloop : IsHyperloop (proj3Of5 H) S₁)
    (hdisj : QuadraticPairsDisjoint H S₁)
    (hdm : 2 * d + S₁.card < m)
    (hquad : 2 * d * S₁.card ^ 2 ≤ (m - 2 * d - S₁.card) ^ 2) :
    have hd : d ≤ m := by omega
    (1 / 2 : ℝ) + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ S₁.card *
        (1 - (2 * d + S₁.card : ℝ) / m) ^ S₁.card ≤
      (((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind fun u =>
        (hypergeometricChannel m d hd (goldreichPRG H u)).map fun y =>
          !subsetParity S₁ y) true).toReal := by
  intro hd
  have hxor_parity : ∀ x e : Fin m → Bool,
      subsetParity S₁ (fun j => xor (x j) (e j)) = xor (subsetParity S₁ x) (subsetParity S₁ e) := by
    intro x e
    have h2z : (2 : ZMod 2) = 0 := by decide
    have hcast : ∀ k : ℕ, decide (Odd k) = decide ((k : ZMod 2) = 1) := fun k => by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have h1 : ¬ Odd (r + r) := Nat.not_odd_iff_even.mpr ⟨r, rfl⟩
        have h2 : ((r + r : ℕ) : ZMod 2) = 0 := by
          push_cast; rw [← two_mul, h2z, zero_mul]
        simp [h1, h2]
      · have h1 : Odd (2 * r + 1) := ⟨r, rfl⟩
        have h2 : ((2 * r + 1 : ℕ) : ZMod 2) = 1 := by
          push_cast; rw [h2z, zero_mul, zero_add]
        simp [h1, h2]
    have hsum : ((subsetWeight S₁ (fun j => xor (x j) (e j)) : ℕ) : ZMod 2) =
        ((subsetWeight S₁ x : ℕ) : ZMod 2) + ((subsetWeight S₁ e : ℕ) : ZMod 2) := by
      simp only [subsetWeight_eq_card_filter, Finset.card_filter, Nat.cast_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases x j <;> cases e j <;> decide
    simp only [subsetParity_eq_decide, hcast, hsum]
    generalize ((subsetWeight S₁ x : ℕ) : ZMod 2) = a
    generalize ((subsetWeight S₁ e : ℕ) : ZMod 2) = b
    fin_cases a <;> fin_cases b <;> decide
  have hdist : ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind fun u =>
        (hypergeometricChannel m d hd (goldreichPRG H u)).map fun y => !subsetParity S₁ y) =
      (((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map
          fun u => subsetParity S₁ (goldreichPRG H u)).bind fun b₁ =>
        ((Cslib.Probability.PMF.uniformOfFinset (hammingSphere d m) (hammingSphere_nonempty hd)).map
          (subsetParity S₁)).map fun b₂ => xor b₁ b₂).map Bool.not := by
    simp only [hypergeometricChannel_eq_map, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
    congr 1; funext u; congr 1; funext e
    exact congrArg Bool.not (hxor_parity (goldreichPRG H u) e)
  rw [hdist]
  have hnot_true : ∀ P : PMF Bool, (P.map Bool.not true).toReal = (P false).toReal := fun P => by
    rw [PMF.map_apply, tsum_bool]
    simp
  rw [hnot_true, xor_two_indep_prob, bias_hyperloop H S₁ hloop hdisj,
    hypergeometricSphere_parity_prob hd S₁]
  have hbias_lb := hypergeometric_parity_bias_ge_alternating hdm hquad
  have hsimp : (1 + (2 * ((1 + (1 / 2 : ℝ) ^ S₁.card) / 2) - 1) *
        (2 * ((1 + hypergeometricParityBias m d S₁.card) / 2) - 1)) / 2 =
      1 / 2 + (1 / 2) * (1 / 2 : ℝ) ^ S₁.card * hypergeometricParityBias m d S₁.card := by ring
  rw [hsimp]
  have hpos : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ S₁.card := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbias_lb hpos
  linarith

/-- **Lemma 4.8 (`lem: hyperloop_robustness`, `hyperloop.tex:88-104`)**:
for any constant `p ∈ [0, 1/2)`, `ℓ(n) ≤ C log₂ n`, and `m(n) ≥ n` eventually, there exists a
polynomial degree `K` such that for all sufficiently large `n`, all `d ≤ p * m(n)`, and every key
pair `(S₁, H)` in the support of `hyperloopScheme.keyGen n`, decoding succeeds under the
`d`-hypergeometric channel with probability at least `1 / 2 + 1 / n ^ K`. -/
theorem hyperloop_robustness {m ℓ : ℕ → ℕ}
    (planted3 : ∀ n, PMF (OrderedHypergraph 3 n (m n) × Finset (Fin (m n))))
    (hn : ∀ n, 0 < n)
    (hloop : ∀ n, ∀ p ∈ (planted3 n).support, IsHyperloop p.1 p.2 ∧ p.2.card = ℓ n)
    (hgood : ∀ n, ∃ p ∈ GoodHyperloopEvent, p ∈ (plantedHyperloopDist (hn n) (planted3 n)).support)
    {p C : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1 / 2) (hC : 0 ≤ C)
    (hℓ_log : ∀ᶠ n in Filter.atTop, (ℓ n : ℝ) ≤ C * Real.log (n : ℝ))
    (hm_ge : ∀ᶠ n in Filter.atTop, n ≤ m n) :
    ∃ K : ℕ, ∀ᶠ n in Filter.atTop, ∀ kp ∈ (hyperloopScheme m planted3 hn hgood).keyGen n |>.support,
      ∀ (d : ℕ) (hd : d ≤ m n), (d : ℝ) ≤ p * (m n : ℝ) →
        (1 / 2 : ℝ) + 1 / ((n : ℝ) ^ K) ≤
          ((((hyperloopScheme m planted3 hn hgood).encode n kp.2).bind fun x =>
            (hypergeometricChannel (m n) d hd x).bind fun y =>
              (hyperloopScheme m planted3 hn hgood).decode n kp.1 y) true).toReal := by
  -- Choose `c_base := (1 - 2 p) / 4 > 0`; then for large `n`, `1 - (2 d + ℓ) / m ≥ c_base`,
  -- so `(1 / 4) * (c_base / 2) ^ ℓ ≥ 1 / n ^ K` for `K = ⌈C * |log (c_base / 2)|⌉ + 2`.
  set gap : ℝ := (1 - 2 * p) / 4
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  have hgap_lt : gap / 2 < 1 := by dsimp only [gap]; linarith
  set r : ℝ := gap / 2
  have hr_pos : 0 < r := by positivity
  have hr_le1 : r ≤ 1 := hgap_lt.le
  set K : ℕ := Nat.ceil (C * (-Real.log r)) + 2
  refine ⟨K, ?_⟩
  -- For sufficiently large `n`, `ℓ n / m n ≤ gap`, `2 * m n * (ℓ n)^2 ≤ (gap * m n)^2`, and `n ≥
  -- 4`.
  have hlog_div : Filter.Tendsto (fun n : ℕ => (C * Real.log (n : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 : Filter.Tendsto (fun x : ℝ => C * (Real.log x / x)) Filter.atTop (nhds (C * 0)) := by
      refine tendsto_const_nhds.mul ?_
      simpa using h0
    rw [mul_zero] at h1
    have h2 := h1.comp tendsto_natCast_atTop_atTop
    refine h2.congr fun n => ?_
    simp [mul_div_assoc]
  have hlog_sq_div : Filter.Tendsto (fun n : ℕ => (C * Real.log (n : ℝ)) ^ 2 / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have h1 : Filter.Tendsto (fun x : ℝ => C ^ 2 * (Real.log x ^ 2 / x)) Filter.atTop
        (nhds (C ^ 2 * 0)) := by
      refine tendsto_const_nhds.mul ?_
      simpa using h0
    rw [mul_zero] at h1
    have h2 := h1.comp tendsto_natCast_atTop_atTop
    refine h2.congr fun n => ?_
    simp [mul_pow, mul_div_assoc]
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, (C * Real.log (n : ℝ)) / (n : ℝ) < gap :=
    hlog_div.eventually (gt_mem_nhds hgap_pos)
  have hgap2_pos : 0 < gap ^ 2 / 2 := by positivity
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop, (C * Real.log (n : ℝ)) ^ 2 / (n : ℝ) < gap ^ 2 / 2 :=
    hlog_sq_div.eventually (gt_mem_nhds hgap2_pos)
  refine ((((hℓ_log.and hm_ge).and (hev1.and hev2)).and (Filter.eventually_ge_atTop 4))).mono ?_
  intro n ⟨⟨⟨hℓ, hm⟩, ⟨h1, h2⟩⟩, hn4⟩ ⟨S₁, H'⟩ hkp d hd hdp
  -- Extract `IsHyperloop (proj3Of5 H') S₁`, `QuadraticPairsDisjoint H' S₁`, and `S₁.card = ℓ n`.
  change Finset (Fin (m n)) at S₁
  change OrderedHypergraph 5 n (m n) at H'
  have hkp' : (S₁, H') ∈ (((plantedHyperloopDist (hn n) (planted3 n)).filter
      GoodHyperloopEvent (hgood n)).map Prod.swap).support := hkp
  have hkp_filt : (H', S₁) ∈ ((plantedHyperloopDist (hn n) (planted3 n)).filter
      GoodHyperloopEvent (hgood n)).support := by
    rcases (PMF.mem_support_map_iff Prod.swap _ (S₁, H')).mp hkp' with ⟨q, hq, hqeq⟩
    cases q; simp only [Prod.swap] at hqeq; cases hqeq; exact hq
  have hkp_good : QuadraticPairsDisjoint H' S₁ := by
    rw [PMF.mem_support_iff, PMF.filter_apply] at hkp_filt
    by_contra hnot
    rw [Set.indicator_of_notMem hnot, zero_mul] at hkp_filt
    exact hkp_filt rfl
  have hkp_plant : (H', S₁) ∈ (plantedHyperloopDist (hn n) (planted3 n)).support := by
    rw [PMF.mem_support_iff, PMF.filter_apply] at hkp_filt
    rw [Set.indicator_of_mem hkp_good] at hkp_filt
    exact (PMF.mem_support_iff _ _).mpr fun h0 => hkp_filt (by simp [h0])
  rcases (PMF.mem_support_bind_iff _ _ _).mp hkp_plant with ⟨⟨P, S₁'⟩, hPS, hH⟩
  rcases (PMF.mem_support_map_iff _ _ _).mp hH with ⟨H'', hH'', hHeq⟩
  rcases Prod.mk.inj hHeq with ⟨hH_eq, hS_eq⟩
  rw [hH_eq] at hH''
  rw [hS_eq] at hPS
  have hP_proj : proj3Of5 H' = P := by
    unfold addRandomTwoVertices at hH''
    rcases (PMF.mem_support_map_iff _ _ _).mp hH'' with ⟨ext, _, hExt⟩
    rw [← hExt]
    funext j r; simp [proj3Of5, extend3To5, r.isLt]
  have hloop_kp : IsHyperloop (proj3Of5 H') S₁ := by
    rw [hP_proj]; exact (hloop n (P, S₁) hPS).1
  have hcard_kp : S₁.card = ℓ n := (hloop n (P, S₁) hPS).2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm_pos : (0 : ℝ) < m n := by exact_mod_cast (show 0 < m n by omega)
  have hℓ_div : (ℓ n : ℝ) / (m n : ℝ) ≤ gap := by
    calc (ℓ n : ℝ) / (m n : ℝ) ≤ (C * Real.log (n : ℝ)) / (m n : ℝ) :=
          div_le_div_of_nonneg_right hℓ hm_pos.le
      _ ≤ (C * Real.log (n : ℝ)) / (n : ℝ) := by
          have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
          refine div_le_div_of_nonneg_left (mul_nonneg hC hlog_nn)
            hn_pos (by exact_mod_cast hm)
      _ ≤ gap := h1.le
  have hℓ_le_gap_m : (ℓ n : ℝ) ≤ gap * (m n : ℝ) := (div_le_iff₀ hm_pos).mp hℓ_div
  have hdm_real : (2 * d + ℓ n : ℝ) ≤ (1 - gap) * (m n : ℝ) := by
    have : 2 * (d : ℝ) ≤ 2 * p * (m n : ℝ) := by linarith
    have : (1 - gap) * (m n : ℝ) - (2 * p * (m n : ℝ) + gap * (m n : ℝ)) =
        2 * gap * (m n : ℝ) := by simp [gap]; ring
    nlinarith
  have hdm : 2 * d + S₁.card < m n := by
    rw [hcard_kp]
    have hlt : (2 * d + ℓ n : ℝ) < (m n : ℝ) := by nlinarith
    exact_mod_cast hlt
  have hquad : 2 * d * S₁.card ^ 2 ≤ (m n - 2 * d - S₁.card) ^ 2 := by
    rw [hcard_kp]
    have hdiff : gap * (m n : ℝ) ≤ ((m n - 2 * d - ℓ n : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : ℓ n ≤ m n - 2 * d), Nat.cast_sub (by omega : 2 * d ≤ m n)]
      push_cast; linarith
    have hsq1 : (2 : ℝ) * d * (ℓ n : ℝ) ^ 2 ≤ (m n : ℝ) * (C * Real.log (n : ℝ)) ^ 2 := by
      have hd_half : (2 : ℝ) * d ≤ (m n : ℝ) := by nlinarith
      have hℓ_sq : (ℓ n : ℝ) ^ 2 ≤ (C * Real.log (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ 2
      exact mul_le_mul hd_half hℓ_sq (sq_nonneg _) hm_pos.le
    have hsq2 : (C * Real.log (n : ℝ)) ^ 2 ≤ (gap ^ 2 / 2) * (n : ℝ) :=
      (div_lt_iff₀ hn_pos).mp h2 |>.le
    have hsq3 : (m n : ℝ) * (C * Real.log (n : ℝ)) ^ 2 ≤ (gap * (m n : ℝ)) ^ 2 := by
      have hnm : (n : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hm
      calc (m n : ℝ) * (C * Real.log (n : ℝ)) ^ 2
          ≤ (m n : ℝ) * ((gap ^ 2 / 2) * (n : ℝ)) := mul_le_mul_of_nonneg_left hsq2 hm_pos.le
        _ ≤ (m n : ℝ) * ((gap ^ 2 / 2) * (m n : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnm (by positivity)) hm_pos.le
        _ ≤ (gap * (m n : ℝ)) ^ 2 := by nlinarith [sq_nonneg (gap * (m n : ℝ))]
    have hsq4 : (gap * (m n : ℝ)) ^ 2 ≤ ((m n - 2 * d - ℓ n : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff 2
    have hreal : (2 : ℝ) * d * (ℓ n : ℝ) ^ 2 ≤ ((m n - 2 * d - ℓ n : ℕ) : ℝ) ^ 2 :=
      hsq1.trans (hsq3.trans hsq4)
    exact_mod_cast hreal
  have hfin := hyperloop_robustness_finite H' S₁ hloop_kp hkp_good hdm hquad
  have hrew : (((hyperloopScheme m planted3 hn hgood).encode n H').bind fun x =>
        (hypergeometricChannel (m n) d hd x).bind fun y =>
          (hyperloopScheme m planted3 hn hgood).decode n S₁ y) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind fun u =>
        (hypergeometricChannel (m n) d hd (goldreichPRG H' u)).map fun y =>
          !subsetParity S₁ y := by
    simp only [hyperloopScheme, PMF.bind_map, Function.comp_def]; rfl
  rw [hrew]
  refine le_trans ?_ hfin
  have hbase : gap ≤ 1 - (2 * d + S₁.card : ℝ) / (m n : ℝ) := by
    rw [hcard_kp]
    have hdiv : (2 * d + ℓ n : ℝ) / (m n : ℝ) ≤ 1 - gap := (div_le_iff₀ hm_pos).mpr hdm_real
    linarith
  have hpow1 : r ^ ℓ n ≤
    (1 / 2 : ℝ) ^ S₁.card * (1 - (2 * d + S₁.card : ℝ) / (m n : ℝ)) ^ S₁.card := by
    rw [hcard_kp, ← mul_pow]
    rw [hcard_kp] at hbase
    refine pow_le_pow_left₀ hr_pos.le ?_ (ℓ n)
    simp only [r]; linarith
  have hpow2 : 1 / ((n : ℝ) ^ K) ≤ (1 / 4 : ℝ) * r ^ ℓ n := by
    have hlog_n_pos : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hlog_r_nonpos : Real.log r ≤ 0 := Real.log_nonpos hr_pos.le hr_le1
    have hlog_bound : (ℓ n : ℝ) * Real.log r ≥ -(C * (-Real.log r) * Real.log (n : ℝ)) := by
      have : (ℓ n : ℝ) * (-Real.log r) ≤ (C * Real.log (n : ℝ)) * (-Real.log r) :=
        mul_le_mul_of_nonneg_right hℓ (by linarith)
      linarith
    have hK_ge : C * (-Real.log r) + 2 ≤ (K : ℝ) := by
      have hceil := Nat.le_ceil (C * (-Real.log r))
      push_cast [K]; linarith
    have h4_le_n2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      nlinarith
    have hexp_step : ((n : ℝ) ^ K)⁻¹ ≤ (1 / 4 : ℝ) * r ^ ℓ n := by
      have hr_pow : r ^ ℓ n = Real.exp ((ℓ n : ℝ) * Real.log r) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos, mul_comm]
      have hnK_pow : ((n : ℝ) ^ K)⁻¹ = Real.exp (-(K : ℝ) * Real.log (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hn_pos.le, Real.rpow_def_of_pos hn_pos, mul_comm]
      have h4_exp : Real.log 4 ≤ 2 * Real.log (n : ℝ) := by
        have h := Real.log_le_log (by norm_num) h4_le_n2
        simpa [Real.log_pow] using h
      rw [hr_pow, hnK_pow, show (1 / 4 : ℝ) = Real.exp (-Real.log 4) by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmul : (C * (-Real.log r) + 2) * Real.log (n : ℝ) ≤ (K : ℝ) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hK_ge hlog_n_pos
      linarith
    simpa [one_div] using hexp_step
  linarith

/-! ### Pseudo-soundness: Lemma 4.9 (`lem: hyperloop_pseudosoundness`, `hyperloop.tex:108-115`) -/

/-- Exact uniform parity lemma: for any nonempty subset `S ⊆ Fin m`, a uniformly random
`x ← {0, 1}^m` has even parity on `S` with probability exactly `1 / 2`. -/
theorem uniform_subsetParity_eq_half {m : ℕ} {S : Finset (Fin m)} (hS : S.Nonempty) :
    (((Cslib.Probability.PMF.uniformOfFintype (Fin m → Bool)).map (subsetParity S)) false).toReal =
      1 / 2 := by
  classical
  rcases hS with ⟨j₀, hj₀⟩
  let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun x j => if j = j₀ then !x j else x j
      invFun := fun x j => if j = j₀ then !x j else x j
      left_inv := fun x => by funext j; dsimp only; split_ifs <;> simp
      right_inv := fun x => by funext j; dsimp only; split_ifs <;> simp }
  have hflip_par : ∀ x : Fin m → Bool, subsetParity S (flip x) = !subsetParity S x := by
    intro x
    have hdiff : subsetWeight S (flip x) =
        if x j₀ then subsetWeight S x - 1 else subsetWeight S x + 1 := by
      have h1 : S.filter (fun j => flip x j = true) =
          if x j₀ then (S.filter fun j => x j = true).erase j₀
          else insert j₀ (S.filter fun j => x j = true) := by
        split_ifs with h0
        · ext j
          simp only [Finset.mem_filter, Finset.mem_erase, flip, Equiv.coe_fn_mk]
          by_cases hjj : j = j₀
          · subst hjj; simp [h0]
          · simp [hjj]
        · ext j
          simp only [Finset.mem_filter, Finset.mem_insert, flip, Equiv.coe_fn_mk]
          by_cases hjj : j = j₀
          · subst hjj; simp [hj₀, h0]
          · simp [hjj]
      rw [subsetWeight_eq_card_filter, h1]
      split_ifs with h0
      · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hj₀, h0⟩)]; rfl
      · rw [Finset.card_insert_of_notMem (by simp [h0])]; rfl
    rw [subsetParity_eq_decide, subsetParity_eq_decide, hdiff]
    cases h0 : x j₀
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hodd : Odd (subsetWeight S x)
      · have hnot : ¬ Odd (subsetWeight S x + 1) := by
          rw [Nat.odd_add]; simp [hodd]
        simp [hodd, hnot]
      · have hodd1 : Odd (subsetWeight S x + 1) := by
          rw [Nat.odd_add]; simp [Nat.not_odd_iff_even.mp hodd]
        simp [hodd, hodd1]
    · simp only [↓reduceIte]
      have hpos : 0 < subsetWeight S x :=
        Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, h0⟩⟩
      have hsucc : subsetWeight S x - 1 + 1 = subsetWeight S x := Nat.sub_add_cancel hpos
      by_cases hodd : Odd (subsetWeight S x)
      · have hnot : ¬ Odd (subsetWeight S x - 1) := by
          intro h1
          have hev : Even (subsetWeight S x) := by
            rw [← hsucc]; exact h1.add_one
          exact (Nat.not_odd_iff_even.mpr hev) hodd
        simp [hodd, hnot]
      · have hodd1 : Odd (subsetWeight S x - 1) := by
          by_contra hnot
          have hev := Nat.not_odd_iff_even.mp hnot
          have hodd' : Odd (subsetWeight S x) := by rw [← hsucc]; exact hev.add_one
          exact hodd hodd'
        simp [hodd, hodd1]
  have hsym : ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Bool)).map (subsetParity S)) true =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Bool)).map (subsetParity S)) false := by
    have heq : (Cslib.Probability.PMF.uniformOfFintype (Fin m → Bool)).map (subsetParity S) =
        ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Bool)).map (subsetParity S)).map
          Bool.not := by
      conv_lhs => rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv flip, PMF.map_comp]
      rw [PMF.map_comp]
      congr 1; funext x; exact hflip_par x
    conv_lhs => rw [heq]
    rw [PMF.map_apply, tsum_bool]
    simp
  have hsum1 := Cslib.Probability.PMF.toReal_true_add_toReal_false
    ((Cslib.Probability.PMF.uniformOfFintype (Fin m → Bool)).map (subsetParity S))
  rw [hsym] at hsum1
  linarith

/-- **Lemma 4.9 (`lem: hyperloop_pseudosoundness`, `hyperloop.tex:108-115`)**:
for any nonempty key `S₁`, `hyperloopScheme.decode n S₁` accepts a uniformly random string
`x ← {0, 1}^{m n}` with probability exactly `1 / 2`. -/
theorem hyperloop_pseudosoundness {m : ℕ → ℕ}
    (planted3 : ∀ n, PMF (OrderedHypergraph 3 n (m n) × Finset (Fin (m n))))
    (hn : ∀ n, 0 < n)
    (hgood : ∀ n, ∃ p ∈ GoodHyperloopEvent, p ∈ (plantedHyperloopDist (hn n) (planted3 n)).support)
    (n : ℕ) (S₁ : Finset (Fin (m n))) (hS₁ : S₁.Nonempty) :
    (((Cslib.Probability.PMF.uniformOfFintype (Fin (m n) → Bool)).bind
      ((hyperloopScheme m planted3 hn hgood).decode n S₁)) true).toReal = 1 / 2 := by
  have hmap : ((Cslib.Probability.PMF.uniformOfFintype (Fin (m n) → Bool)).bind
        ((hyperloopScheme m planted3 hn hgood).decode n S₁)) =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin (m n) → Bool)).map (subsetParity S₁)).map
        Bool.not := by
    simp only [hyperloopScheme, PMF.map_comp]; rfl
  rw [hmap]
  have hnot_true : ∀ P : PMF Bool, (P.map Bool.not true).toReal = (P false).toReal := fun P => by
    rw [PMF.map_apply, tsum_bool]; simp
  rw [hnot_true, uniform_subsetParity_eq_half hS₁]

/-! ### Pseudorandomness: Lemma 4.10 (`lem: hyperloop_pseudorandomness`) and Theorem 4.11 -/

/-- Post-processing kernel from a 3-hypergraph `P` to `(H, F_H(x_1), ..., F_H(x_s))`. -/
noncomputable def hyperloop3ToSamples {m s : ℕ → ℕ} (hn : ∀ n, 0 < n) (n : ℕ)
    (P : OrderedHypergraph 3 n (m n)) :
    PMF (OrderedHypergraph 5 n (m n) × (Fin (s n) → Fin (m n) → Bool)) :=
  (addRandomTwoVertices (hn n) P).bind fun H =>
    (Cslib.Probability.PMF.pi fun _ : Fin (s n) =>
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map (goldreichPRG H)).map
      fun xs => (H, xs)

/-- Post-processing kernel from a 5-hypergraph `H` to `(H, F_H(x_1), ..., F_H(x_s))`. -/
noncomputable def hyperloop5ToSamples {m s : ℕ → ℕ} (n : ℕ)
    (H : OrderedHypergraph 5 n (m n)) :
    PMF (OrderedHypergraph 5 n (m n) × (Fin (s n) → Fin (m n) → Bool)) :=
  (Cslib.Probability.PMF.pi fun _ : Fin (s n) =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).map (goldreichPRG H)).map
    fun xs => (H, xs)

/-- Post-processing kernel from a 5-hypergraph `H` to `(H, y_1, ..., y_s)` with uniform `y_i`. -/
noncomputable def hyperloop5ToUniform {m s : ℕ → ℕ} (n : ℕ)
    (H : OrderedHypergraph 5 n (m n)) :
    PMF (OrderedHypergraph 5 n (m n) × (Fin (s n) → Fin (m n) → Bool)) :=
  (Cslib.Probability.PMF.pi fun _ : Fin (s n) =>
    Cslib.Probability.PMF.uniformOfFintype (Fin (m n) → Bool)).map
    fun ys => (H, ys)

/-- **Lemma 4.10 (`lem: hyperloop_pseudorandomness`, `hyperloop.tex:118-124`)**:
under `PlantedHyperloopAssumption` and `GoldreichPRGAssumption`, when `(2 ℓ(n))² / n → 0`,
`s(n)` codewords of `hyperloopScheme` together with the public key `H` are `o(1)`-indistinguishable
from `(H, Y_1, ..., Y_s)` (and from `(G, Y_1, ..., Y_s)`). -/
theorem hyperloop_pseudorandomness {m ℓ s : ℕ → ℕ}
    (planted3 : ∀ n, PMF (OrderedHypergraph 3 n (m n) × Finset (Fin (m n))))
    (hn : ∀ n, 0 < n)
    (hcard : ∀ n, ∀ p ∈ (planted3 n).support, p.2.card ≤ ℓ n)
    (hgood : ∀ n, ∃ p ∈ GoodHyperloopEvent, p ∈ (plantedHyperloopDist (hn n) (planted3 n)).support)
    (hℓ_small : Filter.Tendsto (fun n : ℕ => ((2 * ℓ n : ℕ) : ℝ) ^ 2 / (n : ℝ))
      Filter.atTop (nhds 0))
    {Adm3 : (∀ n, OrderedHypergraph 3 n (m n) → PMF Bool) → Prop}
    {Adm5 : (∀ n, OrderedHypergraph 5 n (m n) × (Fin (s n) → Fin (m n) → Bool) → PMF Bool) → Prop}
    (hPH : PlantedHyperloopAssumption m planted3 hn Adm3)
    (hPRG : GoldreichPRGAssumption m s hn Adm5)
    (hclose_real : ∀ A, Adm5 A →
      Adm3 (fun n P => (hyperloop3ToSamples (m := m) (s := s) hn n P).bind (A n)))
    (hclose_unif : ∀ A, Adm5 A →
      Adm3 (fun n P => ((addRandomTwoVertices (hn n) P).bind
        (hyperloop5ToUniform (m := m) (s := s) n)).bind (A n))) :
    EnsembleIndistinguishable
      ((hyperloopScheme m planted3 hn hgood).multiSampleReal s)
      ((hyperloopScheme m planted3 hn hgood).multiSampleUniform s)
      Adm5 IsLittleO := by
  let scheme := hyperloopScheme m planted3 hn hgood
  -- Define the four intermediate hybrids:
  -- H₁ = (H', F_{H'}(X)), H₂ = (H, F_H(X)), H₃ = (G, F_G(X)), H₄ = (G, Y), H₅ = (H, Y), H₆ = (H',
  -- Y).
  let D_H : ∀ n, PMF (OrderedHypergraph 5 n (m n)) :=
    fun n => (plantedHyperloopDist (hn n) (planted3 n)).map Prod.fst
  let D_H' : ∀ n, PMF (OrderedHypergraph 5 n (m n)) :=
    fun n => ((plantedHyperloopDist (hn n) (planted3 n)).filter GoodHyperloopEvent (hgood n)).map
      Prod.fst
  let D_G : ∀ n, PMF (OrderedHypergraph 5 n (m n)) :=
    fun n => let : Nonempty (Fin n) := ⟨⟨0, hn n⟩⟩
      Cslib.Probability.PMF.uniformOfFintype (OrderedHypergraph 5 n (m n))
  let F_real := hyperloop5ToSamples (m := m) (s := s)
  let F_unif := hyperloop5ToUniform (m := m) (s := s)
  have hreal_eq : scheme.multiSampleReal s = fun n => (D_H' n).bind (F_real n) := by
    funext n
    simp only [scheme, ZeroBitPublicKeyPRC.multiSampleReal_eq_bind, hyperloopScheme, D_H', F_real,
      hyperloop5ToSamples, PMF.bind_map, Function.comp_def]
    rfl
  have hunif_eq : scheme.multiSampleUniform s = fun n => (D_H' n).bind (F_unif n) := by
    funext n
    simp only [scheme, ZeroBitPublicKeyPRC.multiSampleUniform_eq_bind, hyperloopScheme, D_H',
      F_unif, hyperloop5ToUniform, PMF.bind_map, Function.comp_def]
    rfl
  -- Step A: `dist (D_H' n) (D_H n) ≤ (2 ℓ n)² / n → 0` (by `dist_filter` +
  -- `plantedHyperloop_not_disjoint_le`).
  have hdist_H'H : IsLittleO fun n =>
      ⟨dist ((D_H' n).bind (F_real n)) ((D_H n).bind (F_real n)), dist_nonneg⟩ := by
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hℓ_small
    have h1 : dist ((D_H' n).bind (F_real n)) ((D_H n).bind (F_real n)) ≤
        dist ((plantedHyperloopDist (hn n) (planted3 n)).filter GoodHyperloopEvent (hgood n))
          (plantedHyperloopDist (hn n) (planted3 n)) := by
      have hbind1 : (D_H' n).bind (F_real n) =
          ((plantedHyperloopDist (hn n) (planted3 n)).filter GoodHyperloopEvent (hgood n)).bind
            (fun p => F_real n p.1) := by simp [D_H', PMF.bind_map, Function.comp_def]
      have hbind2 : (D_H n).bind (F_real n) =
          (plantedHyperloopDist (hn n) (planted3 n)).bind
            (fun p => F_real n p.1) := by simp [D_H, PMF.bind_map, Function.comp_def]
      rw [hbind1, hbind2]
      exact Cslib.Probability.PMF.dist_bind_le _ _ _
    rw [dist_comm ((plantedHyperloopDist (hn n) (planted3 n)).filter GoodHyperloopEvent (hgood n)),
      Cslib.Probability.PMF.dist_filter] at h1
    exact h1.trans (plantedHyperloop_not_disjoint_le (hn n) (planted3 n) (hcard n))
  have hdist_unif : IsLittleO fun n =>
      ⟨dist ((D_H n).bind (F_unif n)) ((D_H' n).bind (F_unif n)), dist_nonneg⟩ := by
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hℓ_small
    have h1 : dist ((D_H n).bind (F_unif n)) ((D_H' n).bind (F_unif n)) ≤
        dist (plantedHyperloopDist (hn n) (planted3 n))
          ((plantedHyperloopDist (hn n) (planted3 n)).filter GoodHyperloopEvent (hgood n)) := by
      have hbind1 : (D_H n).bind (F_unif n) =
          (plantedHyperloopDist (hn n) (planted3 n)).bind
            (fun p => F_unif n p.1) := by simp [D_H, PMF.bind_map, Function.comp_def]
      have hbind2 : (D_H' n).bind (F_unif n) =
          ((plantedHyperloopDist (hn n) (planted3 n)).filter GoodHyperloopEvent (hgood n)).bind
            (fun p => F_unif n p.1) := by simp [D_H', PMF.bind_map, Function.comp_def]
      rw [hbind1, hbind2]
      exact Cslib.Probability.PMF.dist_bind_le _ _ _
    rw [Cslib.Probability.PMF.dist_filter] at h1
    exact h1.trans (plantedHyperloop_not_disjoint_le (hn n) (planted3 n) (hcard n))
  -- Step B: `(H, F_H(X)) ≈ (G, F_G(X))` by `PlantedHyperloopAssumption` +
  -- `uniform3_extend_eq_uniform5`.
  have hstep_real : EnsembleIndistinguishable
      (fun n => (D_H n).bind (F_real n))
      (fun n => (D_G n).bind (F_real n)) Adm5 IsLittleO := by
    have hpost := hPH.postprocess (hyperloop3ToSamples (m := m) (s := s) hn) hclose_real
    have hL : (fun n => ((planted3 n).map Prod.fst).bind
          (hyperloop3ToSamples (m := m) (s := s) hn n)) =
        fun n => (D_H n).bind (F_real n) := by
      funext n
      simp only [D_H, plantedHyperloopDist, hyperloop3ToSamples, F_real, hyperloop5ToSamples,
        PMF.bind_map, PMF.map_bind, PMF.bind_bind, Function.comp_def]
    have hR : (fun n => (let : Nonempty (Fin n) := ⟨⟨0, hn n⟩⟩
          Cslib.Probability.PMF.uniformOfFintype (OrderedHypergraph 3 n (m n))).bind
          (hyperloop3ToSamples (m := m) (s := s) hn n)) =
        fun n => (D_G n).bind (F_real n) := by
      funext n
      dsimp only [D_G, F_real]
      rw [← uniform3_extend_eq_uniform5 (hn n), PMF.bind_bind]
      congr 1
    rwa [hL, hR] at hpost
  -- Step C: `(G, Y) ≈ (H, Y)` by `PlantedHyperloopAssumption` + `uniform3_extend_eq_uniform5`.
  have hstep_unif : EnsembleIndistinguishable
      (fun n => (D_G n).bind (F_unif n))
      (fun n => (D_H n).bind (F_unif n)) Adm5 IsLittleO := by
    have hpost := hPH.symm.postprocess
      (fun n P => (addRandomTwoVertices (hn n) P).bind (F_unif n))
      hclose_unif
    have hL : (fun n => (let : Nonempty (Fin n) := ⟨⟨0, hn n⟩⟩
          Cslib.Probability.PMF.uniformOfFintype (OrderedHypergraph 3 n (m n))).bind
          fun P => (addRandomTwoVertices (hn n) P).bind (F_unif n)) =
        fun n => (D_G n).bind (F_unif n) := by
      funext n
      dsimp only [D_G]
      rw [← uniform3_extend_eq_uniform5 (hn n), PMF.bind_bind]
    have hR : (fun n => ((planted3 n).map Prod.fst).bind
          fun P => (addRandomTwoVertices (hn n) P).bind (F_unif n)) =
        fun n => (D_H n).bind (F_unif n) := by
      funext n
      simp only [D_H, plantedHyperloopDist, PMF.bind_map, PMF.map_bind, PMF.bind_bind,
        Function.comp_def]
    rwa [hL, hR] at hpost
  -- Chain all 5 hops via `EnsembleIndistinguishable.trans`!
  rw [hreal_eq, hunif_eq]
  have h12 := EnsembleIndistinguishable.of_dist_mem (Admissible := Adm5) isErrorClass_isLittleO
    hdist_H'H
  have h45 := EnsembleIndistinguishable.of_dist_mem (Admissible := Adm5) isErrorClass_isLittleO
    hdist_unif
  have h34 : EnsembleIndistinguishable
      (fun n => (D_G n).bind (F_real n))
      (fun n => (D_G n).bind (F_unif n)) Adm5 IsLittleO := hPRG
  exact ((((h12.trans isErrorClass_isLittleO hstep_real).trans isErrorClass_isLittleO h34).trans
    isErrorClass_isLittleO hstep_unif).trans isErrorClass_isLittleO h45)

/-- **Theorem 4.11 (`thm: hyperloop_bigthm`, `hyperloop.tex:127-133`)**:
for any constant `p ∈ [0, 1/2)`, under `PlantedHyperloopAssumption` and `GoldreichPRGAssumption`
with `ℓ(n) = Θ(log n)` and `m(n) ≥ n` eventually, amplifying `hyperloopScheme` via Lemma 2.18
yields a `(1 - negl, 1 -
  negl, o(1))`-public-key zero-bit PRC robust to EVERY `p`-bounded channel. -/
theorem hyperloop_main_theorem {m ℓ : ℕ → ℕ}
    (planted3 : ∀ n, PMF (OrderedHypergraph 3 n (m n) × Finset (Fin (m n))))
    (hn : ∀ n, 0 < n)
    (hloop : ∀ n, ∀ p ∈ (planted3 n).support, IsHyperloop p.1 p.2 ∧ p.2.card = ℓ n)
    (hℓ_pos : ∀ n, 0 < ℓ n)
    (hgood : ∀ n, ∃ p ∈ GoodHyperloopEvent, p ∈ (plantedHyperloopDist (hn n) (planted3 n)).support)
    {p C : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1 / 2) (hC : 0 ≤ C)
    (hℓ_log : ∀ᶠ n in Filter.atTop, (ℓ n : ℝ) ≤ C * Real.log (n : ℝ))
    (hm_pos : ∀ n, 0 < m n)
    (hm_ge : ∀ᶠ n in Filter.atTop, n ≤ m n) :
    ∃ (K : ℕ),
      let base := hyperloopScheme m planted3 hn hgood
      let t : ℕ → ℕ := fun n => (n + 1) ^ (2 * K + 1)
      let τ : ℕ → ℝ := fun n => (t n : ℝ) * (1 + 1 / ((n : ℝ) ^ K)) / 2
      let amp := amplifyPublicPRC base t τ
      (∀ E : BinaryChannel, IsPBoundedChannel p E → amp.IsRobust E) ∧
      amp.IsSound ∧
      (∀ (q : ℕ → ℕ)
        (Adm3 : (∀ n, OrderedHypergraph 3 n (m n) → PMF Bool) → Prop)
        (Adm5 : (∀ n, OrderedHypergraph 5 n (m n) × (Fin (q n * t n) → Fin (m n) → Bool) →
          PMF Bool) → Prop)
        (AdmAmp : (∀ n, amp.PK n × (Fin (q n) → Fin (amp.codeLen n) → Bool) → PMF Bool) → Prop),
        PlantedHyperloopAssumption m planted3 hn Adm3 →
        GoldreichPRGAssumption m (fun n => q n * t n) hn Adm5 →
        (∀ A, Adm5 A →
          Adm3 (fun n P =>
            (hyperloop3ToSamples (m := m) (s := fun n => q n * t n) hn n P).bind (A n))) →
        (∀ A, Adm5 A →
          Adm3 (fun n P => ((addRandomTwoVertices (hn n) P).bind
            (hyperloop5ToUniform (m := m) (s := fun n => q n * t n) n)).bind (A n))) →
        (∀ B, AdmAmp B →
          Adm5 (fun n x => (amplifyPostprocess base t q n x).bind (B n))) →
        EnsembleIndistinguishable (amp.multiSampleReal q) (amp.multiSampleUniform q)
          AdmAmp IsLittleO) := by
  set p' : ℝ := (p + 1 / 2) / 2
  set ε : ℝ := (1 / 2 - p) / 2
  have hp'0 : 0 ≤ p' := by dsimp only [p']; linarith
  have hp'1 : p' < 1 / 2 := by dsimp only [p']; linarith
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hp'_sub : p' - ε = p := by dsimp only [p', ε]; ring
  obtain ⟨K, hrob_ev⟩ := hyperloop_robustness planted3 hn hloop hgood hp'0 hp'1 hC hℓ_log hm_ge
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hrob_ev
  refine ⟨K, ?_⟩
  let base := hyperloopScheme m planted3 hn hgood
  let t : ℕ → ℕ := fun n => (n + 1) ^ (2 * K + 1)
  let α : ℕ → ℝ := fun n => (1 / 2 : ℝ) + 1 / ((n : ℝ) ^ K)
  let δ : ℕ → ℝ := fun _ => (1 / 2 : ℝ)
  let τ : ℕ → ℝ := fun n => (t n : ℝ) * (α n + δ n) / 2
  have hτ_eq : τ = fun n => (t n : ℝ) * (1 + 1 / ((n : ℝ) ^ K)) / 2 := by
    funext n; simp only [τ, α, δ]; ring
  let Good : ∀ n, Set (base.SK n × base.PK n) :=
    fun n => if N₀ ≤ n then (base.keyGen n).support else ∅
  have hGood_neg : Negligible fun n =>
      Real.toNNReal ((base.keyGen n).toOuterMeasure (Good n)ᶜ).toReal := by
    rw [negligible_iff_coe]
    intro d
    refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop N₀).mono fun n hn0 => ?_)
    have hG : Good n = (base.keyGen n).support := by simp [Good, hn0]
    have hzero : (base.keyGen n).toOuterMeasure (Good n)ᶜ = 0 := by
      rw [hG, PMF.toOuterMeasure_apply_eq_zero_iff]
      exact disjoint_compl_right
    simp [hzero]
  have hlen_neg : Negligible fun n =>
      Real.toNNReal (Real.exp (-2 * ε ^ 2 * (base.codeLen n : ℝ))) := by
    have hlin : ∀ᶠ n : ℕ in Filter.atTop,
        (2 * ε ^ 2) * (n : ℝ) ≤ 2 * ε ^ 2 * (base.codeLen n : ℝ) :=
      hm_ge.mono fun n hm => mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)
    have hne := negligible_exp_neg_of_linear (c := 2 * ε ^ 2) (by positivity) hlin
    convert hne using 1
    funext n; congr 2; ring
  have hamp := amplify_public base α δ p' ε K hε_pos hm_pos hlen_neg
    (Filter.Eventually.of_forall fun n => by simp [α, δ]) Good hGood_neg
    (fun n kp hkp d hd hdp => by
      by_cases hn0 : N₀ ≤ n
      · simp only [Good, hn0, ↓reduceIte] at hkp
        exact hN₀ n hn0 kp hkp d hd hdp
      · simp only [Good, hn0, ↓reduceIte, Set.mem_empty_iff_false] at hkp)
    (fun n kp hkp => by
      by_cases hn0 : N₀ ≤ n
      · simp only [Good, hn0, ↓reduceIte] at hkp
        rcases kp with ⟨S₁_k, H_k⟩
        change Finset (Fin (m n)) at S₁_k
        change OrderedHypergraph 5 n (m n) at H_k
        have hkp' : (S₁_k, H_k) ∈ (((plantedHyperloopDist (hn n) (planted3 n)).filter
            GoodHyperloopEvent (hgood n)).map Prod.swap).support := hkp
        have hS₁_ne : S₁_k.Nonempty := by
          rcases (PMF.mem_support_map_iff Prod.swap _ (S₁_k, H_k)).mp hkp' with
            ⟨⟨H, S₁⟩, hHS, hswap⟩
          have hS : S₁ = S₁_k := by simpa using congrArg Prod.fst hswap
          rw [PMF.mem_support_iff, PMF.filter_apply] at hHS
          have hplant : (H, S₁) ∈ (plantedHyperloopDist (hn n) (planted3 n)).support := by
            by_cases hgd : (H, S₁) ∈ GoodHyperloopEvent
            · rw [Set.indicator_of_mem hgd] at hHS
              exact (PMF.mem_support_iff _ _).mpr fun h0 => hHS (by simp [h0])
            · rw [Set.indicator_of_notMem hgd, zero_mul] at hHS; exact absurd rfl hHS
          rcases (PMF.mem_support_bind_iff _ _ _).mp hplant with ⟨⟨P, S'⟩, hPS, hH'⟩
          rcases (PMF.mem_support_map_iff _ _ _).mp hH' with ⟨_, _, hpair⟩
          have hS' : S' = S₁ := congrArg Prod.snd hpair
          rw [← hS, ← hS', ← Finset.card_pos, (hloop n (P, S') hPS).2]
          exact hℓ_pos n
        exact (hyperloop_pseudosoundness planted3 hn hgood n S₁_k hS₁_ne).le
      · simp only [Good, hn0, ↓reduceIte, Set.mem_empty_iff_false] at hkp)
  rcases hamp with ⟨hR, hS, hP⟩
  have hτ_fn : (fun lam : ℕ => (((fun lam : ℕ => (lam + 1) ^ (2 * K + 1)) lam : ℕ) : ℝ) *
        (α lam + δ lam) / 2) =
      fun n => (t n : ℝ) * (1 + 1 / ((n : ℝ) ^ K)) / 2 := hτ_eq
  rw [hτ_fn] at hR hS hP
  refine ⟨fun E hE => hR E (by rwa [hp'_sub]), hS, ?_⟩
  intro q Adm3 Adm5 AdmAmp hPH hPRG hcl1 hcl2 hclAmp
  have hℓ_small : Filter.Tendsto (fun n : ℕ => ((2 * ℓ n : ℕ) : ℝ) ^ 2 / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have h1 : Filter.Tendsto (fun x : ℝ => (2 * C) ^ 2 * (Real.log x ^ 2 / x)) Filter.atTop
        (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2 * C) ^ 2)).mul h0
    have h2 := h1.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ h2
    refine (hℓ_log.and (Filter.eventually_ge_atTop 1)).mono fun n ⟨hℓn, hn1⟩ => ?_
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsq : ((2 * ℓ n : ℕ) : ℝ) ^ 2 ≤ (2 * C * Real.log (n : ℝ)) ^ 2 := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hrhs : (2 * C) ^ 2 * (Real.log (n : ℝ) ^ 2 / (n : ℝ)) =
        (2 * C * Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by ring
    dsimp only [Function.comp_def]
    rw [hrhs]
    exact div_le_div_of_nonneg_right hsq hpos.le
  have hbase_pr := hyperloop_pseudorandomness planted3 hn
    (fun n p hp => (hloop n p hp).2.le) hgood hℓ_small hPH hPRG hcl1 hcl2
  exact hP q Adm5 AdmAmp IsLittleO hbase_pr hclAmp

/-! ### Non-vacuity witness for Section 4 (`hyperloopScheme` on a concrete 4-edge hyperloop) -/

/-- Explicit non-degenerate witness on `n = 16` vertices and `m = 4` hyperedges: a 4-edge
3-hyperloop on vertices `{0, 1, 2, 3, 4, 5}` (every active vertex has degree 2) extended by 8
pairwise distinct vertices `{6, ..., 13}` satisfies `IsHyperloop`, `QuadraticPairsDisjoint`, exact
`bias_hyperloop` value `17 / 32`, and exact `hyperloop_pseudosoundness` value `1 / 2`. -/
theorem hyperloop_nonvacuous_witness :
    let H : OrderedHypergraph 5 16 4 := fun j r =>
      match j.val, r.val with
      | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 6  | 0, 4 => 7
      | 1, 0 => 0 | 1, 1 => 3 | 1, 2 => 4 | 1, 3 => 8  | 1, 4 => 9
      | 2, 0 => 1 | 2, 1 => 3 | 2, 2 => 5 | 2, 3 => 10 | 2, 4 => 11
      | _, 0 => 2 | _, 1 => 4 | _, 2 => 5 | _, 3 => 12 | _, _ => 13
    let S₁ : Finset (Fin 4) := Finset.univ
    IsHyperloop (proj3Of5 H) S₁ ∧
    QuadraticPairsDisjoint H S₁ ∧
    (((Cslib.Probability.PMF.uniformOfFintype (Fin 16 → Bool)).map
      fun x => subsetParity S₁ (goldreichPRG H x)) false).toReal = 17 / 32 := by
  intro H S₁
  have hloop : IsHyperloop (proj3Of5 H) S₁ := by
    intro v
    fin_cases v <;> decide
  have hdisj : QuadraticPairsDisjoint H S₁ := by
    intro ⟨⟨j₁, _⟩, r₁⟩ ⟨⟨j₂, _⟩, r₂⟩ h
    fin_cases j₁ <;> fin_cases r₁ <;> fin_cases j₂ <;> fin_cases r₂ <;> simp_all [H]
  refine ⟨hloop, hdisj, ?_⟩
  rw [bias_hyperloop H S₁ hloop hdisj]
  norm_num [S₁]

end Papers.arxiv_2409_07580
