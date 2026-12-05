module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Sherstov, Andrey A.
   Storozhenko, "The Communication Complexity of Approximating Matrix Rank", arXiv:2410.20094,
   https://arxiv.org/abs/2410.20094. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.MultiPass
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2410_20094.Communication
public import Papers.arxiv_2410_20094.LinearAlgebra

import CslibFrontier.Probability.PMF.Event
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Streaming Reduction and Communication Problems

Formalization of the partial-function multi-pass streaming reduction (Section 3.8) and the
communication problems and communication-free reductions (Sections 2.9 and 5.1) of Alexander A.
Sherstov and Andrey A. Storozhenko, *The Communication Complexity of Approximating Matrix Rank*
(`arXiv:2410.20094`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.rankTotal`, `rankFn`, `rankProblem`: total and partial matrix-rank
  communication problems.
* `Papers.arxiv_2410_20094.detFn`, `detProblem`: partial determinant communication problem.
* `Papers.arxiv_2410_20094.rankDetFn`, `rankDetProblem`: rank-versus-determinant problem.
* `Papers.arxiv_2410_20094.intersectTotal`, `sumTotal`, `intersectProblem`, `sumProblem`:
  total and partial subspace-intersection and subspace-sum communication problems.

## Main results

* `rcc_le_of_multiPass_spaceLE`: multi-pass streaming space lower-bound reduction for partial
  Boolean functions using `Cslib.Streaming.MultiPass.Randomized`.
* `commReduces_rankProblem_rankTotal`, `commReduces_rankProblem_pad`: rank problem reductions.
* `prop:possible-intersections-and-sums` (`exists_finrank_sup_eq_iff`,
  `exists_finrank_inf_eq_iff`).
* `prop:INTERSECT-reductions` (`commReduces_intersect_zero`).
* `prop:SUM-INTERSECT-reductions` (`sumProblem_eq_intersectProblem`,
  `sumTotal_eq_intersectTotal`).
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix Cslib.Communication Cslib.Probability Cslib.Streaming

/-! ### Multi-pass streaming space reduction for partial Boolean functions -/

section StreamingReduction

/-- **Multi-pass streaming space bounds randomized communication for partial Boolean functions**
(extending `Cslib.Streaming.MultiPass.Randomized.ecomplexityFun_le_of_spaceLE` to partial functions
`F : X → Y → Option Bool`): if a `k`-pass randomized streaming algorithm `μ` uses space at most `s`
bits on streams of length at most `m` and computes `F` on `u x ++ v y` with error `ε ≥ 0`, then
`R_ε(F) ≤ (2 * k - 1) * s + 1`. -/
theorem rcc_le_of_multiPass_spaceLE {σ α β X Y : Type*}
    (μ : MultiPass.Randomized σ α β) {k m s : ℕ} (hk : 0 < k)
    (hμ : μ.SpaceLE k m s) (u : X → List α) (v : Y → List α)
    (hm : ∀ x y, (u x ++ v y).length ≤ m) (d : β → Bool)
    (F : X → Y → Option Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hF : ∀ x y b, F x y = some b →
      (μ.toOuterMeasure {A | d (A.run k (u x ++ v y)) ≠ b}).toReal ≤ ε) :
    rcc ε F ≤ (2 * k - 1) * s + 1 := by
  classical
  let P : MultiPass σ α β → Protocol X Y Bool := fun A ↦
    if h : A.SpaceLE k m s then A.toProtocol k m s h.choose u v d else Protocol.output false
  refine (rcc_le_depth (μ := μ.map P) ?_).trans
    (Cslib.Probability.PMF.maxCost_map_le_of_le Protocol.depth P μ fun A hA ↦ by
      simp only [P, dite_eq_left (hμ A hA)]
      exact A.depth_toProtocol_le hk m s _ u v d)
  rw [publicCoin_solves_partialRel_iff hε]
  intro x y b hFxy
  rw [PMF.toOuterMeasure_map_apply]
  refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (PMF.toOuterMeasure_mono _ fun A ⟨hA, hsupp⟩ ↦ ?_)).trans (hF x y b hFxy)
  have hs := hμ A hsupp
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, P, dite_eq_left hs] at hA ⊢
  rwa [A.run_toProtocol hk hs.choose_spec u v d (hm x y)] at hA

end StreamingReduction

/-! ### Section 2.9 & Section 5.1: Communication problems and reductions -/

section Problems

variable (F : Type*) [Field F]

/-- Total matrix rank problem `RANK_r^{F, n, m}(A, B)`: `-1` (`false`) iff `rk(A + B) ≤ r`,
`+1` (`true`) iff `rk(A + B) > r` (`ff-rank.tex:2434`). -/
@[expose] noncomputable def rankTotal (n m r : ℕ) (A B : Matrix (Fin n) (Fin m) F) : Option Bool :=
  some (decide (r < (A + B).rank))

/-- Partial matrix rank function `rank_{r, R}^{F, n, m}(M)`: `-1` (`false`) if `rk M = r`,
`+1` (`true`) if `rk M = R`, `*` (`none`) otherwise (`ff-rank.tex:945`). -/
@[expose] noncomputable def rankFn (n m r R : ℕ) (M : Matrix (Fin n) (Fin m) F) : Option Bool :=
  if M.rank = r then some false
  else if M.rank = R then some true
  else none

/-- Partial matrix rank communication problem `RANK_{r, R}^{F, n, m}(A, B) = rank_{r, R}(A + B)`
(`ff-rank.tex:2442`). -/
@[expose] noncomputable def rankProblem (n m r R : ℕ) (A B : Matrix (Fin n) (Fin m) F) :
    Option Bool :=
  rankFn F n m r R (A + B)

/-- Partial determinant function `det_{a, b}^{F, n}(M)`: `-1` (`false`) if `det M = a`,
`+1` (`true`) if `det M = b`, `*` (`none`) otherwise (`ff-rank.tex:959`). -/
@[expose] def detFn [DecidableEq F] (n : ℕ) (a b : F) (M : Matrix (Fin n) (Fin n) F) :
    Option Bool :=
  if M.det = a then some false
  else if M.det = b then some true
  else none

/-- Partial determinant communication problem `DET_{a, b}^{F, n}(A, B) = det_{a, b}(A + B)`
(`ff-rank.tex:2453`). -/
@[expose] def detProblem [DecidableEq F] (n : ℕ) (a b : F) (A B : Matrix (Fin n) (Fin n) F) :
    Option Bool :=
  detFn F n a b (A + B)

/-- Partial rank-versus-determinant function `rankdet_{r, a}^{F, n}(M)`: `-1` (`false`) if
`rk M = r`, `+1` (`true`) if `det M = a`, `*` (`none`) otherwise (`ff-rank.tex:974`). -/
@[expose] noncomputable def rankDetFn [DecidableEq F] (n r : ℕ) (a : F)
    (M : Matrix (Fin n) (Fin n) F) : Option Bool :=
  if M.rank = r then some false
  else if M.det = a then some true
  else none

/-- Partial rank-versus-determinant communication problem
`RANKDET_{r, a}^{F, n}(A, B) = rankdet_{r, a}(A + B)` (`ff-rank.tex:2465`). -/
@[expose] noncomputable def rankDetProblem [DecidableEq F] (n r : ℕ) (a : F)
    (A B : Matrix (Fin n) (Fin n) F) : Option Bool :=
  rankDetFn F n r a (A + B)

/-- Total subspace intersection problem `INTERSECT_d^{F, n, m, ℓ}(S, T)`: `-1` (`false`) iff
`dim(S ∩ T) ≥ d`, `+1` (`true`) iff `dim(S ∩ T) < d` (`ff-rank.tex:2490`). -/
@[expose] noncomputable def intersectTotal (n m ℓ d : ℕ)
    (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) : Option Bool :=
  some (decide (finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) < d))

/-- Total subspace sum problem `SUM_d^{F, n, m, ℓ}(S, T)`: `-1` (`false`) iff `dim(S + T) ≤ d`,
`+1` (`true`) iff `dim(S + T) > d` (`ff-rank.tex:2491`). -/
@[expose] noncomputable def sumTotal (n m ℓ d : ℕ)
    (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) : Option Bool :=
  some (decide (d < finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F))))

/-- Partial subspace intersection problem `INTERSECT_{d₁, d₂}^{F, n, m, ℓ}(S, T)`:
`-1` (`false`) if `dim(S ∩ T) = d₁`, `+1` (`true`) if `dim(S ∩ T) = d₂`, `*` otherwise
(`ff-rank.tex:2498`). -/
@[expose] noncomputable def intersectProblem (n m ℓ d₁ d₂ : ℕ)
    (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) : Option Bool :=
  if finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) = d₁ then some false
  else if finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) = d₂ then some true
  else none

/-- Partial subspace sum problem `SUM_{d₁, d₂}^{F, n, m, ℓ}(S, T)`:
`-1` (`false`) if `dim(S + T) = d₁`, `+1` (`true`) if `dim(S + T) = d₂`, `*` otherwise
(`ff-rank.tex:2503`). -/
@[expose] noncomputable def sumProblem (n m ℓ d₁ d₂ : ℕ)
    (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) : Option Bool :=
  if finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F)) = d₁ then some false
  else if finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F)) = d₂ then some true
  else none

/-- Evaluation formula for `rankTotal`. -/
theorem rankTotal_apply (n m r : ℕ) (A B : Matrix (Fin n) (Fin m) F) :
    rankTotal F n m r A B = some (decide (r < (A + B).rank)) := rfl

/-- Evaluation formula for `rankFn`. -/
theorem rankFn_apply (n m r R : ℕ) (M : Matrix (Fin n) (Fin m) F) :
    rankFn F n m r R M =
      if M.rank = r then some false else if M.rank = R then some true else none := rfl

/-- Evaluation formula for `rankProblem`. -/
theorem rankProblem_apply (n m r R : ℕ) (A B : Matrix (Fin n) (Fin m) F) :
    rankProblem F n m r R A B = rankFn F n m r R (A + B) := rfl

/-- Evaluation formula for `detFn`. -/
theorem detFn_apply [DecidableEq F] (n : ℕ) (a b : F) (M : Matrix (Fin n) (Fin n) F) :
    detFn F n a b M =
      if M.det = a then some false else if M.det = b then some true else none := rfl

/-- Evaluation formula for `detProblem`. -/
theorem detProblem_apply [DecidableEq F] (n : ℕ) (a b : F) (A B : Matrix (Fin n) (Fin n) F) :
    detProblem F n a b A B = detFn F n a b (A + B) := rfl

/-- Evaluation formula for `rankDetFn`. -/
theorem rankDetFn_apply [DecidableEq F] (n r : ℕ) (a : F) (M : Matrix (Fin n) (Fin n) F) :
    rankDetFn F n r a M =
      if M.rank = r then some false else if M.det = a then some true else none := rfl

/-- Evaluation formula for `rankDetProblem`. -/
theorem rankDetProblem_apply [DecidableEq F] (n r : ℕ) (a : F) (A B : Matrix (Fin n) (Fin n) F) :
    rankDetProblem F n r a A B = rankDetFn F n r a (A + B) := rfl

/-- Evaluation formula for `intersectTotal`. -/
theorem intersectTotal_apply (n m ℓ d : ℕ) (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) :
    intersectTotal F n m ℓ d S T =
      some (decide (finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) < d)) := rfl

/-- Evaluation formula for `intersectProblem`. -/
theorem intersectProblem_apply (n m ℓ d₁ d₂ : ℕ)
    (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) :
    intersectProblem F n m ℓ d₁ d₂ S T =
      if finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) = d₁ then some false
      else if finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) = d₂ then some true
      else none := rfl

/-- `RANK_{r, R}` is a subproblem of `RANK_r` (when `r < R`). -/
theorem commReduces_rankProblem_rankTotal {n m r R : ℕ} (hrR : r < R) :
    CommReduces (rankProblem F n m r R) (rankTotal F n m r) := by
  refine ⟨id, id, fun A B b h ↦ ?_⟩
  simp only [rankProblem, rankFn, rankTotal, id_eq] at h ⊢
  split_ifs at h with h1 h2
  · cases h; simp [h1]
  · cases h; simp [h2, hrR]

/-- Padding with zeros reduces `RANK_{r, R}^{R, R}` to `RANK_{r, R}^{n, m}` for `R ≤ min n m`. -/
theorem commReduces_rankProblem_pad {n m r R : ℕ} (hRn : R ≤ n) (hRm : R ≤ m) :
    CommReduces (rankProblem F R R r R) (rankProblem F n m r R) := by
  classical
  let pad (M : Matrix (Fin R) (Fin R) F) : Matrix (Fin n) (Fin m) F :=
    Matrix.of fun i j ↦
      if hi : i.1 < R then if hj : j.1 < R then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
  have hpad_add (A B : Matrix (Fin R) (Fin R) F) : pad (A + B) = pad A + pad B := by
    ext i j; simp only [pad, Matrix.add_apply, Matrix.of_apply]
    split_ifs <;> simp
  have hpad_rank (M : Matrix (Fin R) (Fin R) F) : (pad M).rank = M.rank := by
    let ιL : (Fin R → F) →ₗ[F] (Fin n → F) :=
      { toFun := fun v i ↦ if hi : i.1 < R then v ⟨i.1, hi⟩ else 0
        map_add' := fun u v ↦ by ext i; by_cases hi : i.1 < R <;> simp [hi]
        map_smul' := fun c v ↦ by ext i; by_cases hi : i.1 < R <;> simp [hi] }
    have hιL_inj : Function.Injective ιL := fun u v h ↦ by
      ext i
      have hi := congrFun h (Fin.castLE hRn i)
      simpa [ιL, i.2] using hi
    let πR : (Fin m → F) →ₗ[F] (Fin R → F) :=
      { toFun := fun w j ↦ w (Fin.castLE hRm j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hπR_surj : Function.Surjective πR := fun v ↦
      ⟨fun j ↦ if hj : j.1 < R then v ⟨j.1, hj⟩ else 0, by ext j; simp [πR, j.2]⟩
    have hcomp : (pad M).mulVecLin = ιL.comp (M.mulVecLin.comp πR) := by
      apply LinearMap.ext; intro w; ext i
      simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, Matrix.mulVec, dotProduct, ιL, πR,
        LinearMap.coe_mk, AddHom.coe_mk, pad, Matrix.of_apply]
      split_ifs with hi
      · rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hRm)) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hRm h)]
          refine Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
        · intro j _ hj
          have hge : ¬(j.1 < R) := by
            intro hlt
            exact hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hge]
      · simp
    change finrank F (LinearMap.range (pad M).mulVecLin) = finrank F (LinearMap.range M.mulVecLin)
    rw [hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_eq_top.mpr hπR_surj,
      Submodule.map_top, (Submodule.equivMapOfInjective _ hιL_inj _).finrank_eq.symm]
  refine ⟨pad, pad, fun A B b h ↦ ?_⟩
  simpa [rankProblem, rankFn, ← hpad_add, hpad_rank] using h

/-- **Possible subspace sum dimensions** (`prop:possible-intersections-and-sums` (i),
`ff-rank.tex:2521`): for `max m ℓ ≤ n`, there exist subspaces `S, T ≤ F^n` of dimensions `m, ℓ`
with `dim(S + T) = d` iff `max m ℓ ≤ d ≤ min (m + ℓ) n`. -/
theorem exists_finrank_sup_eq_iff {n m ℓ d : ℕ} (hm : m ≤ n) (_hℓ : ℓ ≤ n) :
    (∃ (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ),
      finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F)) = d) ↔
    max m ℓ ≤ d ∧ d ≤ min (m + ℓ) n := by
  constructor
  · rintro ⟨S, T, hd⟩
    have hS : m ≤ finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F)) :=
      S.2.symm.trans_le (Submodule.finrank_mono le_sup_left)
    have hT : ℓ ≤ finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F)) :=
      T.2.symm.trans_le (Submodule.finrank_mono le_sup_right)
    have hadd : finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F)) ≤ m + ℓ := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq S.1 T.1
      rw [S.2, T.2] at hmod; omega
    have hn : finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F)) ≤ n := by
      simpa [finrank_fin_fun] using Submodule.finrank_le (S.1 ⊔ T.1 : Submodule F (Fin n → F))
    omega
  · rintro ⟨hlo, hhi⟩
    have hmd : m ≤ d := le_trans (le_max_left _ _) hlo
    have hℓd : ℓ ≤ d := le_trans (le_max_right _ _) hlo
    have hdml : d ≤ m + ℓ := le_trans hhi (min_le_left _ _)
    have hdn : d ≤ n := le_trans hhi (min_le_right _ _)
    classical
    let eB := Pi.basisFun F (Fin n)
    let A : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 < m
    let B : Finset (Fin n) := Finset.univ.filter fun i ↦ d - ℓ ≤ i.1 ∧ i.1 < d
    let S : Submodule F (Fin n → F) := Submodule.span F (eB '' (A : Set (Fin n)))
    let T : Submodule F (Fin n → F) := Submodule.span F (eB '' (B : Set (Fin n)))
    have hcardA : A.card = m := by
      have hbij : A.card = (Finset.range m).card := by
        refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ?_)
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · rw [Finset.mem_range] at hj
          exact ⟨⟨j, by omega⟩, by simp [A, hj], rfl⟩
      simpa using hbij
    have hcardB : B.card = ℓ := by
      have hbij : B.card = (Finset.range ℓ).card := by
        refine Finset.card_bij (fun i _ ↦ i.1 - (d - ℓ)) (fun i hi ↦ ?_)
          (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j hj ↦ ?_)
        · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr (by omega)
        · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          exact Fin.ext (by omega)
        · rw [Finset.mem_range] at hj
          exact ⟨⟨d - ℓ + j, by omega⟩,
            (by simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega),
            (by dsimp only; omega)⟩
      simpa using hbij
    have hU : A ∪ B = Finset.univ.filter fun i : Fin n ↦ i.1 < d := by
      ext i
      simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hcardU : (A ∪ B).card = d := by
      rw [hU]
      have hbij : (Finset.univ.filter fun i : Fin n ↦ i.1 < d).card = (Finset.range d).card := by
        refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · rw [Finset.mem_range] at hj
          exact ⟨⟨j, by omega⟩, by simp [hj], rfl⟩
      simpa using hbij
    have hdim_span (I : Finset (Fin n)) :
        finrank F (Submodule.span F (eB '' (I : Set (Fin n)))) = I.card := by
      have hli : LinearIndependent F (fun i : I ↦ eB i.1) :=
        eB.linearIndependent.comp Subtype.val Subtype.val_injective
      have hrange : Set.range (fun i : I ↦ eB i.1) = eB '' (I : Set (Fin n)) := by
        ext v; simp
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]
    have hdimS : finrank F S = m := by rw [hdim_span A, hcardA]
    have hdimT : finrank F T = ℓ := by rw [hdim_span B, hcardB]
    have hsup : S ⊔ T = Submodule.span F (eB '' ((A ∪ B : Finset (Fin n)) : Set (Fin n))) := by
      rw [← Submodule.span_union, ← Set.image_union, Finset.coe_union]
    refine ⟨⟨S, hdimS⟩, ⟨T, hdimT⟩, ?_⟩
    rw [hsup, hdim_span, hcardU]

/-- **Possible subspace intersection dimensions** (`prop:possible-intersections-and-sums` (ii),
`ff-rank.tex:2524`): for `max m ℓ ≤ n`, there exist subspaces `S, T ≤ F^n` of dimensions `m, ℓ`
with `dim(S ∩ T) = d` iff `m + ℓ - n ≤ d ≤ min m ℓ`. -/
theorem exists_finrank_inf_eq_iff {n m ℓ d : ℕ} (hm : m ≤ n) (hℓ : ℓ ≤ n) :
    (∃ (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ),
      finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) = d) ↔
    m + ℓ ≤ n + d ∧ d ≤ min m ℓ := by
  constructor
  · rintro ⟨S, T, hd⟩
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq S.1 T.1
    rw [S.2, T.2, hd] at hmod
    have hsup_le : finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F)) ≤ n := by
      simpa [finrank_fin_fun] using Submodule.finrank_le (S.1 ⊔ T.1 : Submodule F (Fin n → F))
    have hleS : d ≤ m := hd.symm.trans_le ((Submodule.finrank_mono inf_le_left).trans_eq S.2)
    have hleT : d ≤ ℓ := hd.symm.trans_le ((Submodule.finrank_mono inf_le_right).trans_eq T.2)
    omega
  · rintro ⟨hlo, hhi⟩
    have hsum_bounds : max m ℓ ≤ m + ℓ - d ∧ m + ℓ - d ≤ min (m + ℓ) n := by omega
    obtain ⟨S, T, hsup⟩ := (exists_finrank_sup_eq_iff F hm hℓ).mpr hsum_bounds
    refine ⟨S, T, ?_⟩
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq S.1 T.1
    rw [S.2, T.2, hsup] at hmod
    omega

/-- **Reduction of `INTERSECT_{r, R}` to `INTERSECT_{0, R - r}`**
(`prop:INTERSECT-reductions`, `ff-rank.tex:2562`). -/
theorem commReduces_intersect_zero {n m ℓ r R : ℕ}
    (hr : r < R) (hRm : R ≤ m) (hRℓ : R ≤ ℓ) (hmn : m ≤ n) (_hℓn : ℓ ≤ n) :
    CommReduces (intersectProblem F (n - r) (m - r) (ℓ - r) 0 (R - r))
      (intersectProblem F n m ℓ r R) := by
  classical
  have hrn : r ≤ n := by omega
  let φ : (Fin (n - r) → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun v i ↦ if hi : i.1 < n - r then v ⟨i.1, hi⟩ else 0
      map_add' := fun u v ↦ by ext i; by_cases hi : i.1 < n - r <;> simp [hi]
      map_smul' := fun c v ↦ by ext i; by_cases hi : i.1 < n - r <;> simp [hi] }
  have hφ_inj : Function.Injective φ := fun u v h ↦ by
    ext i
    have hi := congrFun h ⟨i.1, by omega⟩
    simpa [φ, i.2] using hi
  let tail : Submodule F (Fin n → F) :=
    Submodule.span F (Set.range fun j : Fin r ↦ Pi.single (⟨n - r + j.1, by omega⟩ : Fin n) (1 : F))
  have htail_dim : finrank F tail = r := by
    have hli : LinearIndependent F
        (fun j : Fin r ↦ (Pi.single (⟨n - r + j.1, by omega⟩ : Fin n) (1 : F) : Fin n → F)) := by
      have h1 := (Pi.basisFun F (Fin n)).linearIndependent.comp
        (fun j : Fin r ↦ (⟨n - r + j.1, by omega⟩ : Fin n))
        (fun j₁ j₂ h ↦ Fin.ext (by
          have hval : n - r + j₁.1 = n - r + j₂.1 := congrArg Fin.val h
          omega))
      have h1' : LinearIndependent F
          (fun j : Fin r ↦ Pi.basisFun F (Fin n) ⟨n - r + j.1, by omega⟩) := h1
      simpa [Pi.basisFun_apply] using h1'
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hdisj (W : Submodule F (Fin (n - r) → F)) : W.map φ ⊓ tail = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hvW, hvT⟩
    obtain ⟨w, _, rfl⟩ := hvW
    have hmem : ∀ u ∈ tail, ∀ i : Fin n, i.1 < n - r → u i = 0 := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨j, rfl⟩ i hi
        dsimp only
        rw [Pi.single_apply, ite_eq_right_iff]
        intro heq
        have hval : i.1 = n - r + j.1 := congrArg Fin.val heq
        omega
      · intro i _; rfl
      · intro u₁ u₂ _ _ h₁ h₂ i hi; simp [h₁ i hi, h₂ i hi]
      · intro c u _ h₁ i hi; simp [h₁ i hi]
    have hw0 : w = 0 := by
      ext i
      have := hmem (φ w) hvT ⟨i.1, by omega⟩ i.2
      simpa [φ, i.2] using this
    simp [hw0]
  have hext_dim {k : ℕ} (W : SubspaceOfDim F (n - r) k) :
      finrank F ((W.1.map φ) ⊔ tail : Submodule F (Fin n → F)) = k + r := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (W.1.map φ) tail
    rw [hdisj W.1, finrank_bot, add_zero, htail_dim,
      (Submodule.equivMapOfInjective _ hφ_inj _).finrank_eq.symm, W.2] at hmod
    exact hmod
  let liftM (S : SubspaceOfDim F (n - r) (m - r)) : SubspaceOfDim F n m :=
    ⟨S.1.map φ ⊔ tail, by rw [hext_dim S]; omega⟩
  let liftL (T : SubspaceOfDim F (n - r) (ℓ - r)) : SubspaceOfDim F n ℓ :=
    ⟨T.1.map φ ⊔ tail, by rw [hext_dim T]; omega⟩
  have hinf_dim (S : SubspaceOfDim F (n - r) (m - r)) (T : SubspaceOfDim F (n - r) (ℓ - r)) :
      finrank F ((liftM S).1 ⊓ (liftL T).1 : Submodule F (Fin n → F)) =
        finrank F (S.1 ⊓ T.1 : Submodule F (Fin (n - r) → F)) + r := by
    have hsup_eq : (liftM S).1 ⊔ (liftL T).1 = ((S.1 ⊔ T.1).map φ) ⊔ tail := by
      simp only [liftM, liftL, Submodule.map_sup]
      ac_rfl
    have hsup_dim : finrank F ((liftM S).1 ⊔ (liftL T).1 : Submodule F (Fin n → F)) =
        finrank F (S.1 ⊔ T.1 : Submodule F (Fin (n - r) → F)) + r := by
      rw [hsup_eq]
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq ((S.1 ⊔ T.1).map φ) tail
      rw [hdisj (S.1 ⊔ T.1), finrank_bot, add_zero, htail_dim,
        (Submodule.equivMapOfInjective _ hφ_inj _).finrank_eq.symm] at hmod
      exact hmod
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (liftM S).1 (liftL T).1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq S.1 T.1
    rw [(liftM S).2, (liftL T).2, hsup_dim] at h1
    rw [S.2, T.2] at h2
    omega
  refine ⟨liftM, liftL, fun S T b h ↦ ?_⟩
  simp only [intersectProblem, hinf_dim S T] at h ⊢
  split_ifs at h with h1 h2
  · cases h
    simp [h1]
  · cases h
    have heq : finrank F (S.1 ⊓ T.1 : Submodule F (Fin (n - r) → F)) + r = R := by omega
    have hne : R ≠ r := by omega
    simp [heq, hne]

/-- **Equivalence of partial subspace sum and intersection**
(`prop:SUM-INTERSECT-reductions`, `eq:sum-partial-intersect-partial`, `ff-rank.tex:4005`):
for `d, D ≤ m + ℓ`, `SUM_{d, D}^{F, n, m, ℓ} = INTERSECT_{m + ℓ - d, m + ℓ - D}^{F, n, m, ℓ}`. -/
theorem sumProblem_eq_intersectProblem {n m ℓ d D : ℕ} (hd : d ≤ m + ℓ) (hD : D ≤ m + ℓ) :
    sumProblem F n m ℓ d D = intersectProblem F n m ℓ (m + ℓ - d) (m + ℓ - D) := by
  ext S T
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq S.1 T.1
  rw [S.2, T.2] at hmod
  simp only [sumProblem, intersectProblem]
  have h1 : finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F)) = d ↔
      finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) = m + ℓ - d := by omega
  have h2 : finrank F (S.1 ⊔ T.1 : Submodule F (Fin n → F)) = D ↔
      finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) = m + ℓ - D := by omega
  simp [h1, h2]

/-- **Equivalence of total subspace sum and intersection**
(`prop:SUM-INTERSECT-reductions`, `eq:intersect-total-sum-total`, `ff-rank.tex:4006`):
for `d ≤ m + ℓ`, `SUM_d^{F, n, m, ℓ} = INTERSECT_{m + ℓ - d}^{F, n, m, ℓ}`. -/
theorem sumTotal_eq_intersectTotal {n m ℓ d : ℕ} (hd : d ≤ m + ℓ) :
    sumTotal F n m ℓ d = intersectTotal F n m ℓ (m + ℓ - d) := by
  funext S T
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq S.1 T.1
  rw [S.2, T.2] at hmod
  simp only [sumTotal, intersectTotal, Option.some.injEq, decide_eq_decide]
  omega

end Problems

end Papers.arxiv_2410_20094
