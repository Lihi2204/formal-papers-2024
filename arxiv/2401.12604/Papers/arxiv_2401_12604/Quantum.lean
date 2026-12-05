module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Jain, Jiawei Li, Robert Robere,
   Zhiyang Xun, "On Pigeonhole Principles and Ramsey in TFNP", arXiv:2401.12604,
   https://arxiv.org/abs/2401.12604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.KWiseIndependent.Polynomial
public import Papers.arxiv_2401_12604.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total Function `BQP`: `AllZeroColumn` and the Yamakawa–Zhandry Problem in `PAP^{dt}`

This module formalizes Section 6.3 of *On Pigeonhole Principles and Ramsey in TFNP*
(arXiv:2401.12604): the `AllZeroColumn` (`AZC`) and Yamakawa–Zhandry (`YZ`) search problems
using `λ`-wise independent hash families (reusing `Cslib.Probability.IsKWiseIndependentHash` and
`Cslib.Probability.isKWiseIndependentHash_polynomialHash` from `CslibFrontier`), their totality,
and their membership in `PAP^{dt}` (Lemma `lem:azc_pap` and Lemma `lemma:yz`).

## Main definitions

* `azcRel`: the `AllZeroColumn` query search relation (`def:azc`, `main.tex:1726`).
* `yzRel`: the Yamakawa–Zhandry query search relation (`def:YZ`, `main.tex:1703`).
* `polyBoolHash`: `λ`-wise independent Boolean hash family derived from polynomial evaluation
  over a finite field of characteristic `2` (`def:poly-k-wise`, `main.tex:1716`).

## Main results

* `card_goodKeys_eq`: exact key-fiber cardinality `|goodKeys(F, j)| = |Key| / 2 ^ n` from
  `λ`-wise independence (`n ≤ λ`).
* `azcToPigeonRed`, `isDepthBounded_azcToPigeonRed`: depth-`n` decision-tree reduction from
  `AZC` to `t-Pigeon^{m * (|Key| / 2^n)}_{|Key|}` (Lemma `lem:azc_pap`, `main.tex:1741`).
* `isTotal_azcRel`, `isTotal_yzRel`: totality of `AZC` and `YZ` whenever `2 ^ n * t ≤ m`.
* `yzToAzcRed`, `yzToPigeonRed`: depth-`1` reduction `YZ → AZC` and depth-`n` reduction
  `YZ → t-Pigeon` (Lemma `lemma:yz`, `main.tex:1699`).
* `azcFamily_mem_PAPdt`, `yzFamily_mem_PAPdt`: asymptotic `PAP^{dt}` membership of `AZC` and `YZ`.
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib Cslib.Probability

/-! ### Exact fiber cardinality of `λ`-wise independent Boolean matrix families -/

/-- Exact fiber cardinality for a `λ`-wise independent Boolean matrix family `H`: when `n ≤ λ`,
for every column `j : Fin m` and target bit-column `col : Fin n → Bool`, the number of keys `k`
matching `col` on column `j` times `2 ^ n` equals `Fintype.card Key`. -/
theorem card_filter_col_eq_mul_two_pow {Key : Type*} [Fintype Key]
    {n m lam : ℕ} {H : Key → Fin n × Fin m → Bool}
    (hH : IsKWiseIndependentHash lam H) (hlam : n ≤ lam)
    (j : Fin m) (col : Fin n → Bool) :
    (Finset.univ.filter fun k : Key => ∀ i : Fin n, H k (i, j) = col i).card * 2 ^ n =
      Fintype.card Key := by
  classical
  let _ : Nonempty Key := hH.nonempty
  let T : Finset (Fin n × Fin m) := Finset.univ.image fun i : Fin n => (i, j)
  have hTcard : T.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b heq => (Prod.mk.inj heq).1),
      Finset.card_univ, Fintype.card_fin]
  have hTle : T.card ≤ lam := hTcard.le.trans hlam
  let y : T → Bool := fun p => col p.1.1
  have hdens := hH.dens_filter_restrict_eq hTle y
  have hfilt : (Finset.univ.filter fun k : Key => T.restrict (H k) = y) =
      Finset.univ.filter fun k : Key => ∀ i : Fin n, H k (i, j) = col i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Finset.restrict,
      Subtype.forall]
    constructor
    · intro h i
      exact h (i, j) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · intro h p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact h i
  rw [hfilt, hTcard, Fintype.card_bool] at hdens
  -- Unfold `Finset.dens`: `card / Fintype.card Key = (2 ^ n)⁻¹` in `ℚ≥0`.
  have hKpos : (Fintype.card Key : ℚ≥0) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h2pos : ((2 : ℚ≥0) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hdens_div :
      ((Finset.univ.filter fun k : Key => ∀ i : Fin n, H k (i, j) = col i).card : ℚ≥0) /
        (Fintype.card Key : ℚ≥0) = ((2 : ℚ≥0) ^ n)⁻¹ := by
    simpa [Finset.dens] using hdens
  have hq : ((Finset.univ.filter fun k : Key => ∀ i : Fin n, H k (i, j) = col i).card : ℚ≥0) *
      (2 : ℚ≥0) ^ n = (Fintype.card Key : ℚ≥0) := by
    have h1 := congrArg (fun z => z * (Fintype.card Key : ℚ≥0) * (2 : ℚ≥0) ^ n) hdens_div
    rw [div_mul_cancel₀ _ hKpos] at h1
    rw [mul_comm ((2 : ℚ≥0) ^ n)⁻¹, mul_assoc, inv_mul_cancel₀ h2pos, mul_one] at h1
    exact h1
  exact_mod_cast hq

theorem two_pow_dvd_card_key {Key : Type*} [Fintype Key]
    {n m lam : ℕ} {H : Key → Fin n × Fin m → Bool}
    (hH : IsKWiseIndependentHash lam H) (hlam : n ≤ lam) (hm : 0 < m) :
    2 ^ n ∣ Fintype.card Key := by
  have h := card_filter_col_eq_mul_two_pow hH hlam ⟨0, hm⟩ (fun _ => false)
  exact ⟨_, by rw [Nat.mul_comm]; exact h.symm⟩

/-- Instantiating a `λ`-wise independent Boolean matrix family from Vadhan's polynomial hash
(`Cslib.Probability.polynomialHash`, `def:poly-k-wise`, `main.tex:1716`) given an injective
embedding `emb : Fin n × Fin m ↪ F` into a finite field `F` and a surjective additive homomorphism
`proj : F →+ ZMod 2` (e.g., coordinate projection over `𝔽_{2^r}`). -/
def polyBoolHash {F : Type*} [Field F]
    {n m : ℕ} (lam : ℕ) (emb : Fin n × Fin m ↪ F) (proj : F →+ ZMod 2) :
    (Fin lam → F) → Fin n × Fin m → Bool :=
  fun c p => decide (proj (polynomialHash c (emb p)) = 1)

theorem isKWiseIndependentHash_polyBoolHash {F : Type*} [Field F] [Fintype F]
    {n m : ℕ} (lam : ℕ) (emb : Fin n × Fin m ↪ F) (proj : F →+ ZMod 2)
    (hsurj : Function.Surjective proj) :
    IsKWiseIndependentHash lam (polyBoolHash lam emb proj) := by
  classical
  have h1 : IsKWiseIndependentHash lam (fun c x => proj (polynomialHash c x)) :=
    (isKWiseIndependentHash_polynomialHash (F := F) lam).comp_surjective_addMonoidHom proj hsurj
  have h2 : IsKWiseIndependentHash lam (fun c p => proj (polynomialHash c (emb p))) :=
    h1.comp emb.injective
  let e : ZMod 2 ≃ Bool :=
    { toFun := fun z => decide (z.val = 1)
      invFun := fun b => if b then 1 else 0
      left_inv := fun z => by fin_cases z <;> rfl
      right_inv := fun b => by cases b <;> rfl }
  have hmap : polyBoolHash lam emb proj = fun c p => e (proj (polynomialHash c (emb p))) := by
    funext c p
    unfold polyBoolHash
    dsimp only [e]
    generalize proj (polynomialHash c (emb p)) = z
    fin_cases z <;> rfl
  rw [hmap]
  exact h2.map_equiv e

/-! ### `AllZeroColumn` (`def:azc`) and its reduction to `t-Pigeon` (Lemma `lem:azc_pap`) -/

/-- **Definition `def:azc`** (`main.tex:1726`): `AllZeroColumn` for a fixed Boolean matrix family
`H : Key → Fin n × Fin m → Bool`. Given input matrix `F : Fin (n * m) → Bool`, find a key `k`
and `t` columns `S ⊆ Fin m` such that `F(i, j) ⊕ H_k(i, j) = 0` (i.e., `F(i, j) = H_k(i, j)`)
for all `i ∈ Fin n, j ∈ S`. -/
def azcRel {Key : Type*} {n m t : ℕ} (H : Key → Fin n × Fin m → Bool) :
    QueryRel (Fin (n * m)) (Key × Finset (Fin m)) :=
  fun F o =>
    o.2.card = t ∧ ∀ j ∈ o.2, ∀ i : Fin n, F (finProdFinEquiv (i, j)) = H o.1 (i, j)

/-- Helper: given a matrix `F`, column `j`, and rank `r < |Key| / 2^n`, pick the `r`-th key matching
column `j` of `F` (ordered via `eKey : Key ≃ Fin N`). -/
private def nthMatchingKey {Key : Type*}
    {n m N : ℕ} (eKey : Key ≃ Fin N) (H : Key → Fin n × Fin m → Bool)
    (hN : 0 < N) (j : Fin m) (col : Fin n → Bool) (r : ℕ) : Fin N :=
  let good : Finset (Fin N) :=
    Finset.univ.filter fun u : Fin N => ∀ i : Fin n, H (eKey.symm u) (i, j) = col i
  (good.sort (· ≤ ·)).getD r ⟨0, hN⟩

private theorem nthMatchingKey_mem_and_inj {Key : Type*} [Fintype Key]
    {n m lam N : ℕ} (eKey : Key ≃ Fin N) (H : Key → Fin n × Fin m → Bool)
    (hH : IsKWiseIndependentHash lam H) (hlam : n ≤ lam) (hN : 0 < N)
    (j : Fin m) (col : Fin n → Bool) :
    let Q := N / 2 ^ n
    (∀ r : Fin Q, ∀ i : Fin n,
      H (eKey.symm (nthMatchingKey eKey H hN j col r.val)) (i, j) = col i) ∧
    Function.Injective (fun r : Fin Q => nthMatchingKey eKey H hN j col r.val) := by
  classical
  let good : Finset (Fin N) :=
    Finset.univ.filter fun u : Fin N => ∀ i : Fin n, H (eKey.symm u) (i, j) = col i
  have hcard_N : Fintype.card Key = N := by rw [Fintype.card_congr eKey, Fintype.card_fin]
  have hgood_card : good.card = N / 2 ^ n := by
    have hbij : good.card =
        (Finset.univ.filter fun k : Key => ∀ i : Fin n, H k (i, j) = col i).card := by
      refine Finset.card_bij (fun u _ => eKey.symm u) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
      · intro u₁ _ u₂ _ heq; exact eKey.symm.injective heq
      · intro k hk
        refine ⟨eKey k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eKey.symm_apply_apply k⟩
        simpa [eKey.symm_apply_apply] using (Finset.mem_filter.mp hk).2
    have hmul := card_filter_col_eq_mul_two_pow hH hlam j col
    rw [hcard_N, ← hbij] at hmul
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    exact Nat.eq_div_of_mul_eq_left hpos.ne' hmul
  have hlen : (good.sort (· ≤ ·)).length = N / 2 ^ n := by
    rw [Finset.length_sort, hgood_card]
  have hnd : (good.sort (· ≤ ·)).Nodup := Finset.sort_nodup good (· ≤ ·)
  constructor
  · intro r i
    unfold nthMatchingKey
    have hlt : r.val < (good.sort (· ≤ ·)).length := by rw [hlen]; exact r.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    have hmem : (good.sort (· ≤ ·))[r.val] ∈ good :=
      (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hlt)
    exact (Finset.mem_filter.mp hmem).2 i
  · intro r₁ r₂ heq
    unfold nthMatchingKey at heq
    dsimp only at heq
    have h1 : r₁.val < (good.sort (· ≤ ·)).length := by rw [hlen]; exact r₁.isLt
    have h2 : r₂.val < (good.sort (· ≤ ·)).length := by rw [hlen]; exact r₂.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at heq
    have hfin : (⟨r₁.val, h1⟩ : Fin (good.sort (· ≤ ·)).length) = ⟨r₂.val, h2⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) heq
    exact Fin.ext (Fin.mk.inj hfin)

/-- **Lemma `lem:azc_pap`** (`main.tex:1741`, finite reduction):
for any `λ`-wise independent Boolean matrix family `H : Key → Fin n × Fin m → Bool` (`n ≤ λ`,
`N = |Key|`, `Q = N / 2^n`, `1 ≤ t`), there is a depth-`n` decision-tree reduction from
`azcRel H` to `pigeonRel t (m * Q) N hN`. -/
noncomputable def azcToPigeonRed {Key : Type*} [Fintype Key]
    {n m t lam N : ℕ} (eKey : Key ≃ Fin N) (H : Key → Fin n × Fin m → Bool)
    (hH : IsKWiseIndependentHash lam H) (hlam : n ≤ lam) (hN : 0 < N) (ht : 1 ≤ t) :
    DTReduction (azcRel (t := t) H) (pigeonRel t (m * (N / 2 ^ n)) N hN) := by
  classical
  let Q := N / 2 ^ n
  exact
    { f := fun idx =>
        let pair := finProdFinEquiv.symm idx
        let jr := finProdFinEquiv.symm pair.1
        let j : Fin m := jr.1
        let r : Fin Q := jr.2
        let bit : Fin (bitWidth N) := pair.2
        dtQueryList (fun F =>
          encodeFin (nthMatchingKey eKey H hN j (fun i => F (finProdFinEquiv (i, j))) r.val) bit)
          ((List.finRange n).map fun i => finProdFinEquiv (i, j))
          (fun _ => false)
      g := fun S =>
        if hSne : S.Nonempty then
          let p₀ : Fin (m * Q) := hSne.choose
          let jr₀ := finProdFinEquiv.symm p₀
          let j₀ : Fin m := jr₀.1
          let r₀ : Fin Q := jr₀.2
          let cols : Finset (Fin m) := S.image fun p => (finProdFinEquiv.symm p).1
          dtQueryList (fun F =>
            (eKey.symm (nthMatchingKey eKey H hN j₀ (fun i => F (finProdFinEquiv (i, j₀))) r₀.val),
              cols))
            ((List.finRange n).map fun i => finProdFinEquiv (i, j₀))
            (fun _ => false)
        else .leaf (eKey.symm ⟨0, hN⟩, ∅)
      correct := fun F S hS => by
        obtain ⟨hScard, hole, hhole⟩ := hS
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        let p₀ := hSne.choose
        have hp₀S : p₀ ∈ S := hSne.choose_spec
        -- Evaluate `decodeMap` of the constructed instance on any pigeon `p = (j, r)`!
        have hhole_eq : ∀ p : Fin (m * Q),
            let jr := finProdFinEquiv.symm p
            decodeMap hN (fun idx =>
              (dtQueryList (fun F' =>
                encodeFin (nthMatchingKey eKey H hN
                  (finProdFinEquiv.symm (finProdFinEquiv.symm idx).1).1
                  (fun i => F' (finProdFinEquiv (i,
                    (finProdFinEquiv.symm (finProdFinEquiv.symm idx).1).1)))
                  (finProdFinEquiv.symm (finProdFinEquiv.symm idx).1).2.val)
                  (finProdFinEquiv.symm idx).2)
                ((List.finRange n).map fun i =>
                  finProdFinEquiv (i, (finProdFinEquiv.symm (finProdFinEquiv.symm idx).1).1))
                (fun _ => false)).eval F) p =
            nthMatchingKey eKey H hN jr.1 (fun i => F (finProdFinEquiv (i, jr.1))) jr.2.val := by
          intro p
          rw [decodeMap_apply]
          set jr := finProdFinEquiv.symm p
          have hbits : (fun b : Fin (bitWidth N) =>
              (dtQueryList (fun F' =>
                encodeFin (nthMatchingKey eKey H hN
                  (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv (p, b))).1).1
                  (fun i => F' (finProdFinEquiv (i,
                    (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv (p, b))).1).1)))
                  (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv (p, b))).1).2.val)
                  (finProdFinEquiv.symm (finProdFinEquiv (p, b))).2)
                ((List.finRange n).map fun i =>
                  finProdFinEquiv (i,
                    (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv (p, b))).1).1))
                (fun _ => false)).eval F) =
              encodeFin (nthMatchingKey eKey H hN jr.1
                (fun i => F (finProdFinEquiv (i, jr.1))) jr.2.val) := by
            funext b
            rw [eval_dtQueryList]
            simp only [Equiv.symm_apply_apply]
            congr 2; funext i
            have hmem : finProdFinEquiv (i, jr.1) ∈
                (List.finRange n).map fun i' : Fin n => finProdFinEquiv (i', jr.1) :=
              List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
            change (if finProdFinEquiv (i, jr.1) ∈
                (List.finRange n).map (fun i' : Fin n => finProdFinEquiv (i', jr.1))
              then F (finProdFinEquiv (i, jr.1)) else false) = F (finProdFinEquiv (i, jr.1))
            simp only [hmem, ↓reduceIte]
          rw [hbits, decodeFin_encodeFin hN]
        have hmap_S : ∀ p ∈ S,
            nthMatchingKey eKey H hN (finProdFinEquiv.symm p).1
              (fun i => F (finProdFinEquiv (i, (finProdFinEquiv.symm p).1)))
              (finProdFinEquiv.symm p).2.val = hole := by
          intro p hp
          rw [← hhole_eq p]
          exact hhole p hp
        -- Distinct pigeons in `S` have DISTINCT columns `j` (by injectivity of `nthMatchingKey`)!
        have hcol_inj : Set.InjOn (fun p : Fin (m * Q) => (finProdFinEquiv.symm p).1)
            (S : Set (Fin (m * Q))) := by
          intro p₁ hp₁ p₂ hp₂ hjeq
          have he1 := hmap_S p₁ hp₁
          have he2 := hmap_S p₂ hp₂
          have hsame := he1.trans he2.symm
          have hinj := (nthMatchingKey_mem_and_inj eKey H hH hlam hN
            (finProdFinEquiv.symm p₁).1
            (fun i => F (finProdFinEquiv (i, (finProdFinEquiv.symm p₁).1)))).2
          have hr_eq : (finProdFinEquiv.symm p₁).2 = (finProdFinEquiv.symm p₂).2 := by
            apply hinj
            dsimp only
            have hjeq' : (finProdFinEquiv.symm p₁).1 = (finProdFinEquiv.symm p₂).1 := hjeq
            rw [← hjeq'] at hsame
            exact hsame
          exact finProdFinEquiv.symm.injective (Prod.ext hjeq hr_eq)
        -- Evaluate `g S` on `F`!
        dsimp only
        simp only [hSne, ↓reduceDIte]
        rw [eval_dtQueryList]
        let jr₀ := finProdFinEquiv.symm p₀
        have hcol_eq0 : (fun i : Fin n =>
            (if finProdFinEquiv (i, jr₀.1) ∈
              (List.finRange n).map fun i' : Fin n => finProdFinEquiv (i', jr₀.1)
            then F (finProdFinEquiv (i, jr₀.1)) else false)) =
            fun i : Fin n => F (finProdFinEquiv (i, jr₀.1)) := by
          funext i
          have hmem : finProdFinEquiv (i, jr₀.1) ∈
              (List.finRange n).map fun i' : Fin n => finProdFinEquiv (i', jr₀.1) :=
            List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
          simp [hmem]
        have hhole0 : nthMatchingKey eKey H hN jr₀.1
            (fun i => if finProdFinEquiv (i, jr₀.1) ∈
              (List.finRange n).map fun i' : Fin n => finProdFinEquiv (i', jr₀.1)
            then F (finProdFinEquiv (i, jr₀.1)) else false) jr₀.2.val = hole := by
          rw [hcol_eq0]; exact hmap_S p₀ hp₀S
        unfold azcRel
        dsimp only
        rw [hhole0]
        refine ⟨by rw [Finset.card_image_of_injOn hcol_inj, hScard], fun j hj i => ?_⟩
        obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hj
        have hp_hole := hmap_S p hpS
        have hmem := (nthMatchingKey_mem_and_inj eKey H hH hlam hN
          (finProdFinEquiv.symm p).1
          (fun i => F (finProdFinEquiv (i, (finProdFinEquiv.symm p).1)))).1
          (finProdFinEquiv.symm p).2 i
        rw [hp_hole] at hmem
        exact hmem.symm }

theorem isDepthBounded_azcToPigeonRed {Key : Type*} [Fintype Key]
    {n m t lam N : ℕ} (eKey : Key ≃ Fin N) (H : Key → Fin n × Fin m → Bool)
    (hH : IsKWiseIndependentHash lam H) (hlam : n ≤ lam) (hN : 0 < N) (ht : 1 ≤ t) :
    (azcToPigeonRed eKey H hH hlam hN ht).IsDepthBounded n := by
  classical
  refine ⟨fun idx => ?_, fun S => ?_⟩
  · dsimp only [azcToPigeonRed]
    rw [depth_dtQueryList, List.length_map, List.length_finRange]
  · dsimp only [azcToPigeonRed]
    split_ifs
    · rw [depth_dtQueryList, List.length_map, List.length_finRange]
    · simp

/-- Totality of `azcRel` whenever `2 ^ n * t ≤ m` (`1 ≤ t`, `n ≤ λ`). -/
theorem isTotal_azcRel {Key : Type*} [Fintype Key]
    {n m t lam : ℕ} {H : Key → Fin n × Fin m → Bool}
    (hH : IsKWiseIndependentHash lam H) (hlam : n ≤ lam) (ht : 1 ≤ t)
    (hm : 2 ^ n * t ≤ m) :
    IsTotal (azcRel (t := t) H) := by
  classical
  let _ : Nonempty Key := hH.nonempty
  let N := Fintype.card Key
  have hN : 0 < N := Fintype.card_pos
  have eKey : Key ≃ Fin N := Fintype.equivFin Key
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.mul_pos (Nat.two_pow_pos n) ht) hm
  have hdvd : 2 ^ n ∣ N := two_pow_dvd_card_key hH hlam hm_pos
  have hM : (t - 1) * N < m * (N / 2 ^ n) := by
    have hmul : 2 ^ n * (N / 2 ^ n) = N := Nat.mul_div_cancel' hdvd
    have hge : t * N ≤ m * (N / 2 ^ n) := by
      calc t * N = t * (2 ^ n * (N / 2 ^ n)) := by rw [hmul]
        _ = (2 ^ n * t) * (N / 2 ^ n) := by ring
        _ ≤ m * (N / 2 ^ n) := Nat.mul_le_mul_right _ hm
    have hlt : (t - 1) * N < t * N := Nat.mul_lt_mul_of_pos_right (by omega) hN
    omega
  let red := azcToPigeonRed eKey H hH hlam hN ht
  intro F
  obtain ⟨S, hS⟩ := isTotal_pigeonRel ht hN hM (fun j => (red.f j).eval F)
  exact ⟨(red.g S).eval F, red.correct F S hS⟩

/-! ### Yamakawa–Zhandry Problem (`def:YZ`) and Reduction to `AZC` / `PAP` (Lemma `lemma:yz`) -/

/-- **Definition `def:YZ`** (`main.tex:1703`): the Yamakawa–Zhandry search problem for an error
correcting code `C : Fin m → Fin n → Fin sigma` and a `λ`-wise independent hash family
`H : Key → Fin n × Fin m → Bool`. Given `n` functions `f_1, ..., f_n : Fin sigma → Bool`, find a
key `k` and `t` codewords `S ⊆ Fin m` such that `f_i(C(j)_i) = H_k(i, j)` for all `j ∈ S, i`. -/
def yzRel {Key : Type*} {n m t sigma : ℕ} (C : Fin m → Fin n → Fin sigma)
    (H : Key → Fin n × Fin m → Bool) :
    QueryRel (Fin (n * sigma)) (Key × Finset (Fin m)) :=
  fun f o =>
    o.2.card = t ∧ ∀ j ∈ o.2, ∀ i : Fin n, f (finProdFinEquiv (i, C j i)) = H o.1 (i, j)

/-- Depth-1 reduction from Yamakawa–Zhandry (`yzRel`) to `AllZeroColumn` (`azcRel`). -/
def yzToAzcRed {Key : Type*} {n m t sigma : ℕ} (C : Fin m → Fin n → Fin sigma)
    (H : Key → Fin n × Fin m → Bool) :
    DTReduction (yzRel (t := t) C H) (azcRel (t := t) H) where
  f idx :=
    let ij := finProdFinEquiv.symm idx
    .node (finProdFinEquiv (ij.1, C ij.2 ij.1)) (.leaf false) (.leaf true)
  g o := .leaf o
  correct f o ho := by
    refine ⟨ho.1, fun j hj i => ?_⟩
    have h := ho.2 j hj i
    simp only [Equiv.symm_apply_apply] at h
    dsimp only [DecisionTree.eval] at h
    cases hv : f (finProdFinEquiv (i, C j i)) <;> simp_all

theorem isDepthBounded_yzToAzcRed {Key : Type*} {n m t sigma : ℕ}
    (C : Fin m → Fin n → Fin sigma) (H : Key → Fin n × Fin m → Bool) :
    (yzToAzcRed (t := t) C H).IsDepthBounded 1 := by
  refine ⟨fun idx => by simp [yzToAzcRed], fun o => by simp [yzToAzcRed]⟩

/-- **Lemma `lemma:yz`** (`main.tex:1699`, finite reduction): composition of `yzToAzcRed` and
`azcToPigeonRed` yields a depth-`n + 1` decision-tree reduction from Yamakawa–Zhandry to
`t-Pigeon^{m * (|Key| / 2^n)}_{|Key|}`! -/
noncomputable def yzToPigeonRed {Key : Type*} [Fintype Key]
    {n m t lam sigma N : ℕ} (eKey : Key ≃ Fin N) (C : Fin m → Fin n → Fin sigma)
    (H : Key → Fin n × Fin m → Bool) (hH : IsKWiseIndependentHash lam H)
    (hlam : n ≤ lam) (hN : 0 < N) (ht : 1 ≤ t) :
    DTReduction (yzRel (t := t) C H) (pigeonRel t (m * (N / 2 ^ n)) N hN) :=
  (yzToAzcRed C H).comp (azcToPigeonRed eKey H hH hlam hN ht)

theorem isDepthBounded_yzToPigeonRed {Key : Type*} [Fintype Key]
    {n m t lam sigma N : ℕ} (eKey : Key ≃ Fin N) (C : Fin m → Fin n → Fin sigma)
    (H : Key → Fin n × Fin m → Bool) (hH : IsKWiseIndependentHash lam H)
    (hlam : n ≤ lam) (hN : 0 < N) (ht : 1 ≤ t) :
    (yzToPigeonRed eKey C H hH hlam hN ht).IsDepthBounded (n + 1) := by
  unfold yzToPigeonRed
  simpa [one_mul] using DTReduction.isDepthBounded_comp
    (isDepthBounded_yzToAzcRed (t := t) C H)
    (isDepthBounded_azcToPigeonRed eKey H hH hlam hN ht)

/-- Totality of Yamakawa–Zhandry (`yzRel`) whenever `2 ^ n * t ≤ m` (`1 ≤ t`, `n ≤ λ`). -/
theorem isTotal_yzRel {Key : Type*} [Fintype Key]
    {n m t lam sigma : ℕ} (C : Fin m → Fin n → Fin sigma)
    {H : Key → Fin n × Fin m → Bool}
    (hH : IsKWiseIndependentHash lam H) (hlam : n ≤ lam) (ht : 1 ≤ t)
    (hm : 2 ^ n * t ≤ m) :
    IsTotal (yzRel (t := t) C H) := by
  intro f
  obtain ⟨o, ho⟩ :=
    isTotal_azcRel hH hlam ht hm (fun idx => ((yzToAzcRed (t := t) C H).f idx).eval f)
  exact ⟨((yzToAzcRed (t := t) C H).g o).eval f, (yzToAzcRed (t := t) C H).correct f o ho⟩

/-! ### Asymptotic `PAP^{dt}` Membership of `AZC` and `YZ` (Lemmas `lem:azc_pap` & `lemma:yz`) -/

/-- A valid family of `AllZeroColumn` instances with `|Key(n)| = 2 ^ k(n)`, `k(n)` and `t(n)`
polynomially bounded in `log(n * m(n))`, `t(n) ≥ 2`, `n ≤ λ(n)`, and `2^n * t(n) ≤ m(n)`. -/
structure AZCParams where
  /-- Number of columns `m(n)` at security parameter `n`. -/
  m : ℕ → ℕ
  /-- Target number of matching columns `t(n)` at parameter `n`. -/
  t : ℕ → ℕ
  /-- Independence parameter `λ(n)` of the hash family `H(n)`. -/
  lam : ℕ → ℕ
  /-- Key bit-length `k(n)` with `|Key(n)| = 2 ^ k(n)`. -/
  keyBits : ℕ → ℕ
  /-- Finite key space `Key(n)`. -/
  Key : ℕ → Type
  /-- `Fintype` structure on `Key n` at every parameter `n`. -/
  [keyFintype : ∀ n, Fintype (Key n)]
  /-- `DecidableEq` structure on `Key n` at every parameter `n`. -/
  [keyDecEq : ∀ n, DecidableEq (Key n)]
  /-- Bijection identifying `Key(n)` with `Fin (2 ^ keyBits n)`. -/
  eKey : ∀ n, Key n ≃ Fin (2 ^ keyBits n)
  /-- `λ(n)`-wise independent Boolean matrix family `H(n)`. -/
  H : ∀ n, Key n → Fin n × Fin (m n) → Bool
  hH : ∀ n, IsKWiseIndependentHash (lam n) (H n)
  hlam : ∀ n, n ≤ lam n
  ht : ∀ n, 2 ≤ t n
  hm : ∀ n, 2 ^ n * t n ≤ m n
  hkey_poly : ∃ C c : ℕ, ∀ n, keyBits n ≤ C * (logSize (n * m n)) ^ c + C
  ht_poly : ∃ C c : ℕ, ∀ n, t n ≤ C * (logSize (n * m n)) ^ c + C

/-- `Fintype` instance on the key space `P.Key n` of an `AZCParams` family. -/
instance AZCParams.instFintypeKey (P : AZCParams) (n : ℕ) : Fintype (P.Key n) :=
  P.keyFintype n

/-- `DecidableEq` instance on the key space `P.Key n` of an `AZCParams` family. -/
instance AZCParams.instDecidableEqKey (P : AZCParams) (n : ℕ) : DecidableEq (P.Key n) :=
  P.keyDecEq n

/-- The `AllZeroColumn` `SearchFamily` associated with `P : AZCParams`. -/
def azcFamily (P : AZCParams) : SearchFamily where
  inputLen n := n * P.m n
  Out n := P.Key n × Finset (Fin (P.m n))
  rel n := azcRel (t := P.t n) (P.H n)
  total n :=
    isTotal_azcRel (P.hH n) (P.hlam n) (by have := P.ht n; omega) (P.hm n)

/-- Depth-1 reduction lifting tight `t-Pigeon` from `2 ^ k₁` holes to `2 ^ k₂` holes (`k₁ ≤ k₂`)
by adding `t - 1` static dummy pigeons per extra hole `2 ^ k₁, ..., 2 ^ k₂ - 1`. -/
private def pigeonPow2EmbedReduction {t k₁ k₂ : ℕ} (ht : 2 ≤ t) (hk : k₁ ≤ k₂) :
    DTReduction (pigeonRel t ((t - 1) * 2 ^ k₁ + 1) (2 ^ k₁) (Nat.two_pow_pos k₁))
      (pigeonRel t ((t - 1) * 2 ^ k₂ + 1) (2 ^ k₂) (Nat.two_pow_pos k₂)) :=
  let N₁ := 2 ^ k₁
  let N₂ := 2 ^ k₂
  have hN₁ : 0 < N₁ := Nat.two_pow_pos k₁
  have hN₂ : 0 < N₂ := Nat.two_pow_pos k₂
  have hNle : N₁ ≤ N₂ := Nat.pow_le_pow_right (by omega) hk
  { f := fun idx =>
      let pb := finProdFinEquiv.symm idx
      if hp : pb.1.val < (t - 1) * N₁ + 1 then
        if hk0 : k₁ = 0 then .leaf false
        else if hb : pb.2.val < bitWidth N₁ then
          .node (finProdFinEquiv (⟨pb.1.val, hp⟩, ⟨pb.2.val, hb⟩)) (.leaf false) (.leaf true)
        else .leaf false
      else
        let d := pb.1.val - ((t - 1) * N₁ + 1)
        let hole : Fin N₂ := ⟨N₁ + d / (t - 1), by
          have hlt : d < (t - 1) * (N₂ - N₁) := by
            have : pb.1.val < (t - 1) * N₂ + 1 := pb.1.isLt
            have hmul : (t - 1) * N₁ + (t - 1) * (N₂ - N₁) = (t - 1) * N₂ := by
              rw [← Nat.mul_add, Nat.add_sub_of_le hNle]
            omega
          have hdiv : d / (t - 1) < N₂ - N₁ := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
            rw [Nat.mul_comm]; exact hlt)
          omega⟩
        .leaf (encodeFin hole pb.2)
    g := fun S => .leaf (S.attach.image fun p =>
      if hp : p.1.val < (t - 1) * N₁ + 1 then ⟨p.1.val, hp⟩ else ⟨0, by omega⟩)
    correct := fun x S hS => by
      classical
      obtain ⟨hScard, hole, hhole⟩ := hS
      let y : Fin (((t - 1) * N₂ + 1) * bitWidth N₂) → Bool := fun idx =>
        (let pb := finProdFinEquiv.symm idx
         if hp : pb.1.val < (t - 1) * N₁ + 1 then
           if hk0 : k₁ = 0 then DecisionTree.leaf false
           else if hb : pb.2.val < bitWidth N₁ then
             .node (finProdFinEquiv (⟨pb.1.val, hp⟩, ⟨pb.2.val, hb⟩)) (.leaf false) (.leaf true)
           else .leaf false
         else
           let d := pb.1.val - ((t - 1) * N₁ + 1)
           let h' : Fin N₂ := ⟨N₁ + d / (t - 1), by
             have hlt : d < (t - 1) * (N₂ - N₁) := by
               have : pb.1.val < (t - 1) * N₂ + 1 := pb.1.isLt
               have hmul : (t - 1) * N₁ + (t - 1) * (N₂ - N₁) = (t - 1) * N₂ := by
                 rw [← Nat.mul_add, Nat.add_sub_of_le hNle]
               omega
             have hdiv : d / (t - 1) < N₂ - N₁ := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
               rw [Nat.mul_comm]; exact hlt)
             omega⟩
           .leaf (encodeFin h' pb.2)).eval x
      have hhole' : ∀ p ∈ S, decodeMap hN₂ y p = hole := hhole
      have hdec_lt : ∀ (p : Fin ((t - 1) * N₂ + 1)) (hp : p.val < (t - 1) * N₁ + 1),
          decodeMap hN₂ y p = ⟨(decodeMap hN₁ x ⟨p.val, hp⟩).val,
            lt_of_lt_of_le (decodeMap hN₁ x ⟨p.val, hp⟩).isLt hNle⟩ := by
        intro p hp
        by_cases hk0 : k₁ = 0
        · subst hk0
          have h0 : (decodeMap hN₁ x ⟨p.val, hp⟩).val = 0 := by
            have := (decodeMap hN₁ x ⟨p.val, hp⟩).isLt; dsimp only [N₁] at this; omega
          have hbits : (fun b : Fin (bitWidth N₂) => y (finProdFinEquiv (p, b))) =
              fun _ => false := by
            funext b; dsimp only [y]; simp only [Equiv.symm_apply_apply, hp, ↓reduceDIte]; rfl
          apply Fin.ext
          rw [decodeMap_apply, decodeMap_apply, decodeFin_eq_dite, decodeFin_eq_dite, hbits]
          have hfb0 : decodeNat (fun _ : Fin (bitWidth N₂) => false) = 0 := by
            rw [decodeNat_eq_sum]; simp
          simp only [hfb0, hN₂, ↓reduceDIte]
          exact h0.symm
        · have hk1_pos : 0 < k₁ := by omega
          have hbw1 : bitWidth N₁ = k₁ := by
            dsimp only [N₁]; rw [bitWidth_two_pow]; omega
          have hbw_le : bitWidth N₁ ≤ bitWidth N₂ := bitWidth_mono hNle
          have hbits : (fun b : Fin (bitWidth N₂) => y (finProdFinEquiv (p, b))) =
              fun b : Fin (bitWidth N₂) =>
                if hb : b.val < bitWidth N₁ then x (finProdFinEquiv (⟨p.val, hp⟩, ⟨b.val, hb⟩))
                else false := by
            funext b; dsimp only [y]
            simp only [Equiv.symm_apply_apply, hp, hk0, ↓reduceDIte]
            split_ifs with hb
            · dsimp only [DecisionTree.eval]
              cases x (finProdFinEquiv (⟨p.val, hp⟩, ⟨b.val, hb⟩)) <;> rfl
            · rfl
          have hfb : decodeNat (fun b : Fin (bitWidth N₂) =>
                if hb : b.val < bitWidth N₁ then x (finProdFinEquiv (⟨p.val, hp⟩, ⟨b.val, hb⟩))
                else false) =
              decodeNat (fun b : Fin (bitWidth N₁) => x (finProdFinEquiv (⟨p.val, hp⟩, b))) := by
            rw [decodeNat_eq_sum, decodeNat_eq_sum]
            have hfilt : (∑ b : Fin (bitWidth N₂),
                if (if hb : b.val < bitWidth N₁ then
                  x (finProdFinEquiv (⟨p.val, hp⟩, ⟨b.val, hb⟩)) else false)
                then 2 ^ b.val else 0) =
                ∑ b ∈ Finset.univ.filter (fun b : Fin (bitWidth N₂) => b.val < bitWidth N₁),
                  if (if hb : b.val < bitWidth N₁ then
                    x (finProdFinEquiv (⟨p.val, hp⟩, ⟨b.val, hb⟩)) else false)
                  then 2 ^ b.val else 0 := by
              symm; apply Finset.sum_subset (Finset.filter_subset _ _)
              intro b _ hbnot
              have hge : ¬ b.val < bitWidth N₁ := fun h =>
                hbnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp [hge]
            rw [hfilt]
            symm
            refine Finset.sum_nbij
              (fun b : Fin (bitWidth N₁) => ⟨b.val, lt_of_lt_of_le b.isLt hbw_le⟩)
              ?_ ?_ ?_ ?_
            · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩
            · intro a _ b _ heq
              exact Fin.ext (congrArg (Fin.val (n := bitWidth N₂)) heq)
            · intro b hb
              have hblt := (Finset.mem_filter.mp hb).2
              exact ⟨⟨b.val, hblt⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro b _; simp only [b.isLt, ↓reduceDIte, Fin.eta]
          have hlt1 : decodeNat (fun b : Fin (bitWidth N₁) =>
              x (finProdFinEquiv (⟨p.val, hp⟩, b))) < N₁ :=
            lt_of_lt_of_eq (decodeNat_lt_two_pow _) (by rw [hbw1])
          have hlt2 : decodeNat (fun b : Fin (bitWidth N₁) =>
              x (finProdFinEquiv (⟨p.val, hp⟩, b))) < N₂ := lt_of_lt_of_le hlt1 hNle
          apply Fin.ext
          rw [decodeMap_apply, decodeMap_apply, decodeFin_eq_dite, decodeFin_eq_dite, hbits, hfb]
          simp only [hlt1, hlt2, ↓reduceDIte]
      have hdec_ge : ∀ (p : Fin ((t - 1) * N₂ + 1)) (hp : ¬ p.val < (t - 1) * N₁ + 1),
          (decodeMap hN₂ y p).val = N₁ + (p.val - ((t - 1) * N₁ + 1)) / (t - 1) := by
        intro p hp
        let d := p.val - ((t - 1) * N₁ + 1)
        have hlt_d : d < (t - 1) * (N₂ - N₁) := by
          have : p.val < (t - 1) * N₂ + 1 := p.isLt
          have hmul : (t - 1) * N₁ + (t - 1) * (N₂ - N₁) = (t - 1) * N₂ := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hNle]
          omega
        have hdiv : d / (t - 1) < N₂ - N₁ := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
          rw [Nat.mul_comm]; exact hlt_d)
        let h' : Fin N₂ := ⟨N₁ + d / (t - 1), by omega⟩
        have hbits : (fun b : Fin (bitWidth N₂) => y (finProdFinEquiv (p, b))) = encodeFin h' := by
          funext b; dsimp only [y]; simp only [Equiv.symm_apply_apply, hp, ↓reduceDIte]; rfl
        rw [decodeMap_apply, hbits, decodeFin_encodeFin hN₂]
      -- Show `hole.val < N₁`: otherwise at most `t - 1` pigeons in `Fin ((t-1)*N₂ + 1)` map to it!
      have hhole_lt : hole.val < N₁ := by
        by_contra hge
        have hS_sub : S ⊆ Finset.univ.filter fun p : Fin ((t - 1) * N₂ + 1) =>
            ¬ p.val < (t - 1) * N₁ + 1 ∧
            (p.val - ((t - 1) * N₁ + 1)) / (t - 1) = hole.val - N₁ := by
          intro p hpS
          have hp_eq := hhole' p hpS
          have hnotlt : ¬ p.val < (t - 1) * N₁ + 1 := by
            intro hlt
            have h1 := congrArg Fin.val (hp_eq.symm.trans (hdec_lt p hlt))
            have h2 := (decodeMap hN₁ x ⟨p.val, hlt⟩).isLt
            dsimp only [N₁] at hge h1 h2
            omega
          have hval := congrArg Fin.val hp_eq
          rw [hdec_ge p hnotlt] at hval
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotlt, by omega⟩
        have hcard_le : (Finset.univ.filter fun p : Fin ((t - 1) * N₂ + 1) =>
            ¬ p.val < (t - 1) * N₁ + 1 ∧
            (p.val - ((t - 1) * N₁ + 1)) / (t - 1) = hole.val - N₁).card ≤ t - 1 := by
          have hinj : Set.InjOn (fun p : Fin ((t - 1) * N₂ + 1) =>
              (⟨(p.val - ((t - 1) * N₁ + 1)) % (t - 1), Nat.mod_lt _ (by omega)⟩ : Fin (t - 1)))
              ((Finset.univ.filter fun p : Fin ((t - 1) * N₂ + 1) =>
                ¬ p.val < (t - 1) * N₁ + 1 ∧
                (p.val - ((t - 1) * N₁ + 1)) / (t - 1) = hole.val - N₁) :
                Set (Fin ((t - 1) * N₂ + 1))) := by
            intro p₁ hp₁ p₂ hp₂ hmod
            have h1 := (Finset.mem_filter.mp hp₁).2
            have h2 := (Finset.mem_filter.mp hp₂).2
            have hmod' : (p₁.val - ((t - 1) * N₁ + 1)) % (t - 1) =
                (p₂.val - ((t - 1) * N₁ + 1)) % (t - 1) := congrArg Fin.val hmod
            have heq_sub : p₁.val - ((t - 1) * N₁ + 1) = p₂.val - ((t - 1) * N₁ + 1) := by
              rw [← Nat.div_add_mod (p₁.val - ((t - 1) * N₁ + 1)) (t - 1),
                  ← Nat.div_add_mod (p₂.val - ((t - 1) * N₁ + 1)) (t - 1),
                  h1.2, h2.2, hmod']
            exact Fin.ext (by omega)
          have := Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
          simpa using this
        have := (Finset.card_le_card hS_sub).trans hcard_le
        omega
      -- Therefore EVERY `p ∈ S` satisfies `p.val < (t - 1) * N₁ + 1`!
      have hall_lt : ∀ p ∈ S, p.val < (t - 1) * N₁ + 1 := by
        intro p hpS
        by_contra hnotlt
        have hval := congrArg Fin.val (hhole' p hpS)
        rw [hdec_ge p hnotlt] at hval
        exact Nat.not_lt.mpr (Nat.le_add_right N₁ _) (hval.symm ▸ hhole_lt)
      -- Hence `g S` is a valid `t`-collision in `pigeonRel t ((t - 1) * N₁ + 1) N₁`!
      rw [pigeonRel_iff]
      dsimp only [DecisionTree.eval]
      refine ⟨?_, ⟨hole.val, hhole_lt⟩, ?_⟩
      · rw [Finset.card_image_of_injective _ (fun a b hab => by
          have ha := hall_lt a.1 a.2
          have hb := hall_lt b.1 b.2
          simp only [ha, hb, ↓reduceDIte] at hab
          have hveq : a.1.val = b.1.val := congrArg (Fin.val (n := (t - 1) * N₁ + 1)) hab
          exact Subtype.ext (Fin.ext hveq)), Finset.card_attach, hScard]
      · intro q hq
        obtain ⟨⟨p, hpS⟩, _, rfl⟩ := Finset.mem_image.mp hq
        have hp_lt := hall_lt p hpS
        simp only [hp_lt, ↓reduceDIte]
        have hval := congrArg Fin.val ((hdec_lt p hp_lt).symm.trans (hhole' p hpS))
        exact Fin.ext hval }

private theorem isDepthBounded_pigeonPow2EmbedReduction {t k₁ k₂ : ℕ} (ht : 2 ≤ t) (hk : k₁ ≤ k₂) :
    (pigeonPow2EmbedReduction ht hk).IsDepthBounded 1 := by
  refine ⟨fun idx => ?_, fun S => by simp [pigeonPow2EmbedReduction]⟩
  dsimp only [pigeonPow2EmbedReduction]
  split_ifs <;> simp

/-- **Lemma `lem:azc_pap`** (`main.tex:1741`): `AZC ∈ PAP^{dt}`. -/
theorem azcFamily_mem_PAPdt (P : AZCParams) : azcFamily P ∈ PAPdt := by
  classical
  -- Reduce `azcFamily P` at parameter `n` to `tightPigeonFamily (fun q => max 2 q) _` at
  -- parameter `q(n) := max (P.keyBits n) (P.t n)`!
  obtain ⟨Ck, ck, hkp⟩ := P.hkey_poly
  obtain ⟨Ct, ct, htp⟩ := P.ht_poly
  let deg := max ck ct + 2
  let B := max Ck Ct + 2
  let K := 20 * (2 * B + 2) ^ 2 + 20
  refine ⟨K, 2 * deg, fun n => ?_⟩
  let L := logSize ((azcFamily P).inputLen n)
  have hL1 : 1 ≤ L := one_le_logSize _
  have hnm : n * P.m n = (azcFamily P).inputLen n := rfl
  let q := max (P.keyBits n) (P.t n)
  have hq_le : q ≤ 2 * B * L ^ deg := by
    have hk : P.keyBits n ≤ Ck * L ^ ck + Ck := hkp n
    have ht : P.t n ≤ Ct * L ^ ct + Ct := htp n
    have hpowk : L ^ ck ≤ L ^ deg := Nat.pow_le_pow_right hL1 (by dsimp [deg]; omega)
    have hpowt : L ^ ct ≤ L ^ deg := Nat.pow_le_pow_right hL1 (by dsimp [deg]; omega)
    have hLdeg : 1 ≤ L ^ deg := one_le_pow₀ hL1
    have hCk : Ck ≤ B := by dsimp [B]; omega
    have hCt : Ct ≤ B := by dsimp [B]; omega
    have hCkL : Ck * L ^ ck ≤ B * L ^ deg := Nat.mul_le_mul hCk hpowk
    have hCtL : Ct * L ^ ct ≤ B * L ^ deg := Nat.mul_le_mul hCt hpowt
    have h1 : P.keyBits n ≤ 2 * B * L ^ deg := by nlinarith
    have h2 : P.t n ≤ 2 * B * L ^ deg := by nlinarith
    exact max_le h1 h2
  have hn_le_L : n ≤ L := by
    by_cases hn0 : n = 0
    · omega
    · have hn1 : 1 ≤ n := by omega
      have h2n_m : 2 ^ n ≤ P.m n := by
        have h1 := P.hm n; have h2 := P.ht n; have h3 := Nat.two_pow_pos n; nlinarith
      have h2n : 2 ^ n ≤ n * P.m n := by nlinarith
      dsimp only [L, azcFamily]; rw [logSize_eq_clog]
      exact (Nat.clog_pow 2 n (by omega)).symm.le.trans (Nat.clog_mono_right 2 (by omega))
  refine ⟨q, ?_, ?_, ?_⟩
  · -- Target `logSize ≤ K * L ^ (2 * deg) + K`!
    have hup := logSize_tightPigeon_le (t := fun m => max 2 m) (C := 2) (c := 1)
      (fun m => by simp; omega) q
    have hq1 : q + 1 ≤ (2 * B + 1) * L ^ deg := by
      have : 1 ≤ L ^ deg := one_le_pow₀ hL1; nlinarith
    have hsq : (q + 1) ^ 2 ≤ (2 * B + 1) ^ 2 * L ^ (2 * deg) := by
      calc (q + 1) ^ 2 ≤ ((2 * B + 1) * L ^ deg) ^ 2 := Nat.pow_le_pow_left hq1 2
        _ = (2 * B + 1) ^ 2 * (L ^ deg) ^ 2 := Nat.mul_pow _ _ 2
        _ = (2 * B + 1) ^ 2 * L ^ (2 * deg) := by rw [← pow_mul, Nat.mul_comm deg 2]
    have hleK : 4 * (2 * B + 1) ^ 2 ≤ K := by dsimp [K]; nlinarith
    have hL2 : 1 ≤ L ^ (2 * deg) := one_le_pow₀ hL1
    calc logSize ((tightPigeonFamily (fun m => max 2 m) (fun _ => le_max_left 2 _)).inputLen q)
        ≤ 4 * (q + 1) ^ 2 + 8 := hup
      _ ≤ 4 * ((2 * B + 1) ^ 2 * L ^ (2 * deg)) + 8 := by nlinarith
      _ = (4 * (2 * B + 1) ^ 2) * L ^ (2 * deg) + 8 := by ring
      _ ≤ K * L ^ (2 * deg) + K := by dsimp [K]; nlinarith
  · -- Reduction: `azcToPigeonRed` → restrict pigeons to `(t n - 1) * 2^(keyBits n) + 1` →
    -- pad `t n` up to `max 2 q` → lift holes from `2^(keyBits n)` to `2^q`!
    let N := 2 ^ P.keyBits n
    have hN : 0 < N := Nat.two_pow_pos _
    let Q := N / 2 ^ n
    have hdvd : 2 ^ n ∣ N := two_pow_dvd_card_key (P.hH n) (P.hlam n) (by
      have h1 := P.hm n; have h2 := P.ht n; have h3 := Nat.two_pow_pos n; nlinarith) |> fun h => by
      rwa [Fintype.card_congr (P.eKey n), Fintype.card_fin] at h
    have hM_ge : (P.t n - 1) * N + 1 ≤ P.m n * Q := by
      have hmul : 2 ^ n * Q = N := Nat.mul_div_cancel' hdvd
      have hge : P.t n * N ≤ P.m n * Q := by
        calc P.t n * N = P.t n * (2 ^ n * Q) := by rw [hmul]
          _ = (2 ^ n * P.t n) * Q := by ring
          _ ≤ P.m n * Q := Nat.mul_le_mul_right Q (P.hm n)
      have hlt : (P.t n - 1) * N < P.t n * N :=
        Nat.mul_lt_mul_of_pos_right (by have := P.ht n; omega) hN
      omega
    let r1 := azcToPigeonRed (t := P.t n) (P.eKey n) (P.H n) (P.hH n) (P.hlam n) hN
      (by have := P.ht n; omega)
    let r2 := pigeonRestrictReduction (t := P.t n) hM_ge hN
    have ht_le_q : P.t n ≤ max 2 q := le_trans (le_max_right _ _) (le_max_right 2 _)
    let r3 := pigeonPaddingReduction (M := (P.t n - 1) * N + 1) ht_le_q hN
    let r3c := pigeonRelCast (t := max 2 q) (by
      have ht2 := P.ht n
      have hsub : (P.t n - 1) + (max 2 q - P.t n) = max 2 q - 1 := by omega
      calc ((P.t n - 1) * N + 1) + (max 2 q - P.t n) * N
          = ((P.t n - 1) + (max 2 q - P.t n)) * N + 1 := by ring
        _ = (max 2 q - 1) * N + 1 := by rw [hsub]) hN
    let r4 := pigeonPow2EmbedReduction (t := max 2 q) (le_max_left 2 q)
      (le_max_left (P.keyBits n) (P.t n))
    exact (((r1.comp r2).comp r3).comp r3c).comp r4
  · -- Depth bound: `r1` has depth `n`, each of `r2, r3, r3c, r4` has depth `1`!
    let N := 2 ^ P.keyBits n
    have hN : 0 < N := Nat.two_pow_pos _
    let Q := N / 2 ^ n
    have hdvd : 2 ^ n ∣ N := two_pow_dvd_card_key (P.hH n) (P.hlam n) (by
      have h1 := P.hm n; have h2 := P.ht n; have h3 := Nat.two_pow_pos n; nlinarith) |> fun h => by
      rwa [Fintype.card_congr (P.eKey n), Fintype.card_fin] at h
    have hM_ge : (P.t n - 1) * N + 1 ≤ P.m n * Q := by
      have hmul : 2 ^ n * Q = N := Nat.mul_div_cancel' hdvd
      have hge : P.t n * N ≤ P.m n * Q := by
        calc P.t n * N = P.t n * (2 ^ n * Q) := by rw [hmul]
          _ = (2 ^ n * P.t n) * Q := by ring
          _ ≤ P.m n * Q := Nat.mul_le_mul_right Q (P.hm n)
      have hlt : (P.t n - 1) * N < P.t n * N :=
        Nat.mul_lt_mul_of_pos_right (by have := P.ht n; omega) hN
      omega
    have ht_le_q : P.t n ≤ max 2 q := le_trans (le_max_right _ _) (le_max_right 2 _)
    have h1 := isDepthBounded_azcToPigeonRed (t := P.t n) (P.eKey n) (P.H n) (P.hH n) (P.hlam n) hN
      (by have := P.ht n; omega)
    have h2 := isDepthBounded_pigeonRestrictReduction (t := P.t n) hM_ge hN
    have h3 := isDepthBounded_pigeonPaddingReduction (M := (P.t n - 1) * N + 1) ht_le_q hN
    have h3c := isDepthBounded_pigeonRelCast (t := max 2 q) (by
      have ht2 := P.ht n
      have hsub : (P.t n - 1) + (max 2 q - P.t n) = max 2 q - 1 := by omega
      calc ((P.t n - 1) * N + 1) + (max 2 q - P.t n) * N
          = ((P.t n - 1) + (max 2 q - P.t n)) * N + 1 := by ring
        _ = (max 2 q - 1) * N + 1 := by rw [hsub]) hN
    have h4 := isDepthBounded_pigeonPow2EmbedReduction (t := max 2 q) (le_max_left 2 q)
      (le_max_left (P.keyBits n) (P.t n))
    have hc := DTReduction.isDepthBounded_comp
      (DTReduction.isDepthBounded_comp
        (DTReduction.isDepthBounded_comp
          (DTReduction.isDepthBounded_comp h1 h2) h3) h3c) h4
    have hbound : n * (1 + 1) * (1 + 1) * (1 + 1) * (1 + 1) ≤ K * L ^ (2 * deg) + K := by
      have hLle : L ≤ L ^ (2 * deg) := le_self_pow₀ hL1 (by dsimp [deg]; omega)
      have hK16 : 16 ≤ K := by dsimp [K]; omega
      nlinarith
    exact ⟨fun j => (hc.1 j).trans hbound, fun o => (hc.2 o).trans hbound⟩

/-- A valid family of Yamakawa–Zhandry instances built over `AZCParams` plus an error-correcting
code `C n : Fin (m n) → Fin n → Fin (sigma n)` with `log(n * m(n))` polynomially bounded by
`log(n * sigma(n))`. -/
structure YZParams extends AZCParams where
  /-- Alphabet size `σ(n)` of the error-correcting code `C(n)`. -/
  sigma : ℕ → ℕ
  /-- Codeword map `C(n) : Fin (m n) → Fin n → Fin (sigma n)`. -/
  C : ∀ n, Fin (m n) → Fin n → Fin (sigma n)
  hcode_poly : ∃ A a : ℕ, ∀ n, logSize (n * m n) ≤ A * (logSize (n * sigma n)) ^ a + A

/-- The Yamakawa–Zhandry `SearchFamily` associated with `P : YZParams`. -/
def yzFamily (P : YZParams) : SearchFamily where
  inputLen n := n * P.sigma n
  Out n := P.Key n × Finset (Fin (P.m n))
  rel n := yzRel (t := P.t n) (P.C n) (P.H n)
  total n :=
    isTotal_yzRel (P.C n) (P.hH n) (P.hlam n) (by have := P.ht n; omega) (P.hm n)

/-- **Lemma `lemma:yz`** (`main.tex:1699`): the Yamakawa–Zhandry problem is in `PAP^{dt}`. -/
theorem yzFamily_mem_PAPdt (P : YZParams) : yzFamily P ∈ PAPdt := by
  have hred : PolyLogRed (yzFamily P) (azcFamily P.toAZCParams) := by
    obtain ⟨A, a, hAa⟩ := P.hcode_poly
    refine ⟨A + 1, a, fun n => ⟨n, ?_, yzToAzcRed (P.C n) (P.H n), ?_⟩⟩
    · dsimp only [yzFamily, azcFamily]
      have h := hAa n
      have hpow : 1 ≤ logSize (n * P.sigma n) ^ a := one_le_pow₀ (one_le_logSize _)
      nlinarith
    · have hdb := isDepthBounded_yzToAzcRed (t := P.t n) (P.C n) (P.H n)
      exact ⟨fun j => (hdb.1 j).trans (by omega), fun o => (hdb.2 o).trans (by omega)⟩
  exact polyLogRed_trans hred (azcFamily_mem_PAPdt P.toAZCParams)

end Papers.arxiv_2401_12604
