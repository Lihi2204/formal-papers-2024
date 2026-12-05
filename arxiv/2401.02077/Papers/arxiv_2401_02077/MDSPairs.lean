module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Somphong Jitman, "Characterizations and Constructions of Linear Intersection Pairs of Cyclic
Codes over Finite Fields", arXiv:2401.02077 (v1, 2024), https://arxiv.org/abs/2401.02077v1.
Original paper copyright (c) 2024 Somphong Jitman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Papers.arxiv_2401_02077.Existence

import Mathlib.FieldTheory.Finite.Basic

/-!
# MDS Linear Intersection Pairs of Cyclic Codes

Formalization of Section 3.2 of Somphong Jitman, *"Characterizations and Constructions of Linear
Intersection Pairs of Cyclic Codes over Finite Fields"* (`arXiv:2401.02077v1`).

## Main declarations

* `Papers.arxiv_2401_02077.counterexample_mds_cyclic_zero_dim`: explicit counterexample
  (`F = ZMod 3`, `n = 2`, `k₁ = 0`, `k₂ = 1`, `ℓ = 0`) showing that a `0`-dimensional cyclic code
  cannot be Maximum Distance Separable (`TauCeti.IsMDS`).
* `Papers.arxiv_2401_02077.isMDS_cyclicCodeOfGenPoly_prod_Ico`: Reed–Solomon cyclic MDS theorem
  showing that for a primitive `n`-th root of unity `α` in a field `F` and `1 ≤ k ≤ n`, the
  cyclic code with generator polynomial `∏ i ∈ Finset.Ico b (b + (n - k)), (X - C (α ^ i))` is
  cyclic of dimension `k` and Maximum Distance Separable (`[n, k, n - k + 1]`).
* `Papers.arxiv_2401_02077.exists_isMDS_cyclic_linearIntersectionPair`: existence of a linear
  `ℓ`-intersection pair of `[n, k₁, n - k₁ + 1]` and `[n, k₂, n - k₂ + 1]` MDS cyclic codes over
  `F` when `n ∣ Fintype.card F - 1`, `1 ≤ k₁ ≤ k₂ ≤ n`, `ℓ ≤ k₁`, and `k₁ + k₂ - ℓ ≤ n`.

## Source correspondence

* `main.tex` (`arXiv:2401.02077v1`), Section 3.2 (lines 386–400):
  * Unlabelled theorem (lines 392–395): `counterexample_mds_cyclic_zero_dim`,
    `isMDS_cyclicCodeOfGenPoly_prod_Ico`, `exists_isMDS_cyclic_linearIntersectionPair`.

## Formalization Notes

* `main.tex` (`arXiv:2401.02077v1`), Section 3.2 (line 392):
  states `0 ≤ k₁ ≤ k₂ ≤ n` instead of `1 ≤ k₁ ≤ k₂ ≤ n`. Disproved at `k₁ = 0` (`q = 3`, `n = 2`,
  `k₂ = 1`, `ℓ = 0`) by `counterexample_mds_cyclic_zero_dim` and repaired under `1 ≤ k₁ ≤ k₂ ≤ n`
  in `exists_isMDS_cyclic_linearIntersectionPair`.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2401_02077

section MDSPairs

/-- Counterexample showing that the `0`-dimensional boundary case `k₁ = 0` admits no MDS cyclic
code: for `F = ZMod 3` (`q = 3`), `n = 2` (`2 ∣ 3 - 1`), `k₁ = 0`, `k₂ = 1`, and `ℓ = 0`, all
numerical conditions `0 ≤ ℓ ≤ k₁ ≤ k₂ ≤ n` and `k₁ + k₂ - ℓ ≤ n` hold, yet no `[2, 0, 3]_3` MDS
code exists because any `0`-dimensional code is `⊥`. -/
theorem counterexample_mds_cyclic_zero_dim :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let q := Fintype.card (ZMod 3)
    let n := 2
    let k₁ := 0
    let k₂ := 1
    let ℓ := 0
    n ∣ q - 1 ∧ 0 ≤ ℓ ∧ ℓ ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ n ∧ k₁ + k₂ - ℓ ≤ n ∧
      ¬ ∃ C₁ C₂ : TauCeti.LinearCode (ZMod 3) (Fin n),
          TauCeti.IsCyclicCode C₁ ∧ TauCeti.IsCyclicCode C₂ ∧
          TauCeti.IsMDS C₁ ∧ TauCeti.IsMDS C₂ ∧
          Module.finrank (ZMod 3) C₁ = k₁ ∧ Module.finrank (ZMod 3) C₂ = k₂ ∧
          IsLinearIntersectionPair C₁ C₂ ℓ := by
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  refine ⟨by rw [hcard], le_rfl, le_rfl, by omega, by omega, by omega, ?_⟩
  rintro ⟨C₁, _, _, _, hMDS₁, -, hk₁, -, -⟩
  exact hMDS₁.ne_bot (Submodule.finrank_eq_zero.mp hk₁)

private lemma prod_X_sub_C_dvd_iff_forall_eval_eq_zero {F : Type*} [Field F] {ι : Type*}
    (s : Finset ι) (f : ι → F) (h_inj : Set.InjOn f s) (p : F[X]) :
    (∏ i ∈ s, (X - C (f i))) ∣ p ↔ ∀ i ∈ s, p.eval (f i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    have hs_inj : Set.InjOn f s := h_inj.mono (Finset.subset_insert a s)
    constructor
    · intro hdvd i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
          (dvd_trans (dvd_mul_right _ _) hdvd) (by simp)
      · exact (ih hs_inj p).mp (dvd_trans (dvd_mul_left _ _) hdvd) i his
    · intro heval
      have ha_dvd : X - C (f a) ∣ p :=
        Polynomial.dvd_iff_isRoot.mpr (heval a (Finset.mem_insert_self a s))
      obtain ⟨q, rfl⟩ := ha_dvd
      refine mul_dvd_mul_left (X - C (f a)) ((ih hs_inj q).mpr fun i his ↦ ?_)
      have h0 := heval i (Finset.mem_insert_of_mem his)
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
      have hne : f i - f a ≠ 0 := sub_ne_zero.mpr fun h ↦
        has (h_inj (Finset.mem_insert_of_mem his) (Finset.mem_insert_self a s) h ▸ his)
      exact (mul_eq_zero.mp h0).resolve_left hne

private lemma injOn_pow_Ico_of_isPrimitiveRoot {F : Type*} [Field F] {n : ℕ} {α : F}
    (hα : IsPrimitiveRoot α n) (b m : ℕ) (hm : m ≤ n) :
    Set.InjOn (fun i : ℕ ↦ α ^ i) (Finset.Ico b (b + m)) := by
  intro i hi j hj hij
  rw [Finset.coe_Ico, Set.mem_Ico] at hi hj
  obtain ⟨r₁, rfl⟩ := exists_add_of_le hi.1
  obtain ⟨r₂, rfl⟩ := exists_add_of_le hj.1
  have hr₁ : r₁ < n := by omega
  have hr₂ : r₂ < n := by omega
  dsimp only at hij
  rw [pow_add, pow_add] at hij
  have hpow_eq : α ^ r₁ = α ^ r₂ := mul_left_cancel₀ (pow_ne_zero b (hα.ne_zero (by omega))) hij
  rw [hα.pow_inj hr₁ hr₂ hpow_eq]

/-- Reed–Solomon cyclic MDS theorem: for any primitive `n`-th root of unity `α` in a field `F`
(`n ≠ 0`) and `1 ≤ k ≤ n`, the polynomial `g = ∏ i ∈ Finset.Ico b (b + (n - k)), (X - C (α ^ i))`
is a monic divisor of `X ^ n - 1` of degree `n - k`, generating a cyclic `[n, k, n - k + 1]` MDS
code over `F`. -/
theorem isMDS_cyclicCodeOfGenPoly_prod_Ico {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} [NeZero n] {α : F} (hα : IsPrimitiveRoot α n) (b k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    let g : F[X] := ∏ i ∈ Finset.Ico b (b + (n - k)), (X - C (α ^ i))
    g.Monic ∧
      g ∣ X ^ n - 1 ∧
      g.natDegree = n - k ∧
      TauCeti.IsCyclicCode (TauCeti.cyclicCodeOfGenPoly n g) ∧
      Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g) = k ∧
      TauCeti.IsMDS (TauCeti.cyclicCodeOfGenPoly n g) := by
  intro g
  set m := n - k
  have hm_lt : m < n := by omega
  have hg_monic : g.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hinj_Ico : Set.InjOn (fun i : ℕ ↦ α ^ i) (Finset.Ico b (b + m)) :=
    injOn_pow_Ico_of_isPrimitiveRoot hα b m (Nat.sub_le n k)
  have hg_dvd : g ∣ X ^ n - 1 := by
    refine Finset.prod_dvd_of_coprime (fun i hi j hj hij ↦ ?_) fun i _ ↦ ?_
    · exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hinj_Ico.ne hi hj hij)))
    · rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
        ← pow_mul, mul_comm i n, pow_mul, hα.pow_eq_one, one_pow, sub_self]
  have hg_deg : g.natDegree = m := by
    dsimp [g]
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp_rw [natDegree_X_sub_C]
    simp [m]
  have hcyc : TauCeti.IsCyclicCode (TauCeti.cyclicCodeOfGenPoly n g) :=
    TauCeti.isCyclicCode_cyclicCodeOfGenPoly hg_dvd
  have hfin : Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g) = k :=
    (finrank_cyclicCodeOfGenPoly_eq_iff hg_dvd hkn).mpr hg_deg
  refine ⟨hg_monic, hg_dvd, hg_deg, hcyc, hfin, ?_⟩
  rcases eq_or_lt_of_le hkn with hkn_eq | hkn_lt
  · have hm0 : n - k = 0 := by omega
    have hg1 : g = 1 := by simp [g, hm0]
    rw [hg1, TauCeti.cyclicCodeOfGenPoly_one]
    exact TauCeti.isMDS_top
  · have hm_pos : 1 ≤ m := by omega
    have hm_card : m ≤ Fintype.card (Fin n) := by simp; omega
    let β : Fin n → F := fun j ↦ α ^ (j : ℕ)
    have hβ_inj : Function.Injective β :=
      fun j₁ j₂ h ↦ Fin.ext (hα.pow_inj j₁.isLt j₂.isLt h)
    let u : Fˣ := Units.mk0 (α ^ b) (pow_ne_zero b (hα.ne_zero (NeZero.ne n)))
    let v : Fin n → Fˣ := fun j ↦ u ^ (j : ℕ)
    let D := TauCeti.grsCode β v m
    have hD_mds : TauCeti.IsMDS D := TauCeti.isMDS_grsCode hβ_inj v hm_pos hm_card
    have hD_top : D ≠ ⊤ := by
      intro htop
      have hdim := TauCeti.finrank_grsCode hβ_inj v hm_card
      dsimp [D] at htop
      rw [htop, finrank_top, Module.finrank_fin_fun] at hdim
      omega
    have hdual_mds : TauCeti.IsMDS D.euclideanDual := hD_mds.euclideanDual hD_top
    have hcode_eq : TauCeti.cyclicCodeOfGenPoly n g = D.euclideanDual := by
      have hgen : D = (TauCeti.grsVandermonde β v m).generatedBy :=
        (TauCeti.generatedBy_grsVandermonde β v m).symm
      ext x
      rw [TauCeti.mem_cyclicCodeOfGenPoly,
        prod_X_sub_C_dvd_iff_forall_eval_eq_zero (Finset.Ico b (b + m)) (fun i ↦ α ^ i) hinj_Ico,
        Submodule.mem_euclideanDual]
      constructor
      · intro hx z hz
        rw [hgen, Matrix.mem_generatedBy_iff] at hz
        obtain ⟨a, rfl⟩ := hz
        rw [dotProduct]
        have hsum_swap :
            (∑ j : Fin n, Matrix.vecMul a (TauCeti.grsVandermonde β v m) j * x j) =
            ∑ r : Fin m, a r * (∑ j : Fin n,
              TauCeti.grsVandermonde β v m r j * x j) := by
          simp_rw [Matrix.vecMul_apply, dotProduct, Matrix.col_apply,
            Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
        rw [hsum_swap]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hmem : b + (r : ℕ) ∈ Finset.Ico b (b + m) :=
          Finset.mem_Ico.mpr ⟨Nat.le_add_right b r, Nat.add_lt_add_left r.isLt b⟩
        have hev := hx (b + (r : ℕ)) hmem
        rw [TauCeti.eval_codewordToPoly] at hev
        have hinner : (∑ j : Fin n, TauCeti.grsVandermonde β v m r j * x j) =
            ∑ j : Fin n, x j * (α ^ (b + (r : ℕ))) ^ (j : ℕ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [TauCeti.grsVandermonde_apply, v, u, β, Units.val_pow_eq_pow_val,
            Units.val_mk0]
          rw [← pow_mul α (b + (r : ℕ)) (j : ℕ), mul_comm _ (x j)]
          congr 2
          ring
        rw [hinner, hev, mul_zero]
      · intro hx i hi
        rw [Finset.mem_Ico] at hi
        obtain ⟨r, rfl⟩ := exists_add_of_le hi.1
        have hr_lt : r < m := by omega
        let rFin : Fin m := ⟨r, hr_lt⟩
        have hz_mem : Matrix.vecMul (Pi.single rFin (1 : F)) (TauCeti.grsVandermonde β v m) ∈ D :=
          hgen ▸ Matrix.mem_generatedBy_iff.mpr ⟨Pi.single rFin 1, rfl⟩
        have hdot := hx _ hz_mem
        rw [TauCeti.eval_codewordToPoly, ← hdot, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.vecMul_apply, dotProduct, Finset.sum_eq_single rFin]
        · simp only [Pi.single_eq_same, one_mul, Matrix.col_apply,
            TauCeti.grsVandermonde_apply, v, u, β, Units.val_pow_eq_pow_val, Units.val_mk0, rFin]
          rw [mul_comm (x j)]
          congr 2
          ring
        · intro r' _ hr'
          simp [Pi.single_eq_of_ne hr']
        · intro hr'
          exact absurd (Finset.mem_univ rFin) hr'
    rwa [hcode_eq]

private lemma prod_X_sub_C_union_associated {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    (s₁ s₂ : Finset ι) (f : ι → F)
    (h_inj : ∀ i ∈ s₁ ∪ s₂, ∀ j ∈ s₁ ∪ s₂, i ≠ j → f i ≠ f j) :
    Associated (polyLcm (∏ i ∈ s₁, (X - C (f i))) (∏ i ∈ s₂, (X - C (f i))))
      (∏ i ∈ s₁ ∪ s₂, (X - C (f i))) := by
  refine associated_of_dvd_dvd ?_ ?_
  · exact polyLcm_dvd_iff.mpr
      ⟨Finset.prod_dvd_prod_of_subset s₁ (s₁ ∪ s₂) _ Finset.subset_union_left,
       Finset.prod_dvd_prod_of_subset s₂ (s₁ ∪ s₂) _ Finset.subset_union_right⟩
  · refine Finset.prod_dvd_of_coprime (fun i hi j hj hij ↦ ?_) fun i hi ↦ ?_
    · exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h_inj i hi j hj hij)))
    · rcases Finset.mem_union.mp hi with hi₁ | hi₂
      · exact dvd_trans (Finset.dvd_prod_of_mem (fun x ↦ X - C (f x)) hi₁) (dvd_polyLcm_left _ _)
      · exact dvd_trans (Finset.dvd_prod_of_mem (fun x ↦ X - C (f x)) hi₂) (dvd_polyLcm_right _ _)

private lemma exists_isPrimitiveRoot_of_dvd_card_sub_one (F : Type*) [Field F] [Fintype F]
    {n : ℕ} (hn : n ∣ Fintype.card F - 1) :
    ∃ α : F, IsPrimitiveRoot α n := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_g : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units F]
  obtain ⟨m, hm⟩ := hn
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero, mul_zero] at hm
    have hcard_ge : 2 ≤ Fintype.card F := Fintype.one_lt_card
    omega
  refine ⟨((g ^ m : Fˣ) : F), ?_⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · have h1 : (g ^ m) ^ n = 1 := by
      rw [← pow_mul, mul_comm m n, ← hm, ← hord_g, pow_orderOf_eq_one]
    exact congrArg Units.val h1
  · have hu_pow : (g ^ m) ^ l = 1 := Units.ext (by simpa using hl)
    rw [← pow_mul] at hu_pow
    have hdvd : n * m ∣ m * l := by
      rw [← hm, ← hord_g]
      exact orderOf_dvd_of_pow_eq_one hu_pow
    rw [mul_comm n m] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left hm_pos hdvd

/-- Let `F` be a finite field of order `q` and let `n ≠ 0` satisfy `n ∣ q - 1`. For all integers
`1 ≤ k₁ ≤ k₂ ≤ n` and `0 ≤ ℓ ≤ k₁` with `k₁ + k₂ - ℓ ≤ n`, there exists a linear `ℓ`-intersection
pair of `[n, k₁, n - k₁ + 1]` and `[n, k₂, n - k₂ + 1]` MDS cyclic codes over `F`. -/
theorem exists_isMDS_cyclic_linearIntersectionPair {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n k₁ k₂ ℓ : ℕ} [NeZero n] (hn : n ∣ Fintype.card F - 1)
    (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂n : k₂ ≤ n)
    (hℓ : ℓ ≤ k₁) (hsum : k₁ + k₂ - ℓ ≤ n) :
    ∃ C₁ C₂ : TauCeti.LinearCode F (Fin n),
      TauCeti.IsCyclicCode C₁ ∧ TauCeti.IsCyclicCode C₂ ∧
      TauCeti.IsMDS C₁ ∧ TauCeti.IsMDS C₂ ∧
      Module.finrank F C₁ = k₁ ∧ Module.finrank F C₂ = k₂ ∧
      (C₁ : Set (Fin n → F)).hammingMinDist = n - k₁ + 1 ∧
      (C₂ : Set (Fin n → F)).hammingMinDist = n - k₂ + 1 ∧
      IsLinearIntersectionPair C₁ C₂ ℓ := by
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one F hn
  let b₂ := k₂ - ℓ
  have hb₂_add : b₂ + (n - k₂) = n - ℓ := by omega
  let g₁ : F[X] := ∏ i ∈ Finset.Ico 0 (0 + (n - k₁)), (X - C (α ^ i))
  let g₂ : F[X] := ∏ i ∈ Finset.Ico b₂ (b₂ + (n - k₂)), (X - C (α ^ i))
  obtain ⟨_, hg₁_dvd, _, hcyc₁, hfin₁, hmds₁⟩ :=
    isMDS_cyclicCodeOfGenPoly_prod_Ico hα 0 k₁ hk₁ (hk₁₂.trans hk₂n)
  obtain ⟨_, hg₂_dvd, _, hcyc₂, hfin₂, hmds₂⟩ :=
    isMDS_cyclicCodeOfGenPoly_prod_Ico hα b₂ k₂ (hk₁.trans hk₁₂) hk₂n
  have hIco_union :
      Finset.Ico 0 (0 + (n - k₁)) ∪ Finset.Ico b₂ (b₂ + (n - k₂)) = Finset.Ico 0 (n - ℓ) := by
    rw [hb₂_add]
    ext i
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  have hinj_U :
      ∀ i ∈ Finset.Ico 0 (0 + (n - k₁)) ∪ Finset.Ico b₂ (b₂ + (n - k₂)),
      ∀ j ∈ Finset.Ico 0 (0 + (n - k₁)) ∪ Finset.Ico b₂ (b₂ + (n - k₂)),
      i ≠ j → α ^ i ≠ α ^ j := by
    intro i hi j hj hij
    rw [hIco_union] at hi hj
    exact (injOn_pow_Ico_of_isPrimitiveRoot hα 0 (n - ℓ) (Nat.sub_le n ℓ)).ne
      (by simpa only [Finset.mem_coe, zero_add] using hi)
      (by simpa only [Finset.mem_coe, zero_add] using hj) hij
  have hassoc_lcm := prod_X_sub_C_union_associated
    (Finset.Ico 0 (0 + (n - k₁))) (Finset.Ico b₂ (b₂ + (n - k₂))) (fun i ↦ α ^ i) hinj_U
  have hlcm_deg : (polyLcm g₁ g₂).natDegree = n - ℓ := by
    dsimp [g₁, g₂]
    rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc_lcm), hIco_union,
      natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp_rw [natDegree_X_sub_C]
    simp
  have hinter : IsLinearIntersectionPair (TauCeti.cyclicCodeOfGenPoly n g₁)
      (TauCeti.cyclicCodeOfGenPoly n g₂) ℓ :=
    (isLinearIntersectionPair_cyclicCodeOfGenPoly_iff hg₁_dvd hg₂_dvd
      (hℓ.trans (hk₁₂.trans hk₂n))).mpr hlcm_deg
  have hd₁ : (TauCeti.cyclicCodeOfGenPoly n g₁ : Set (Fin n → F)).hammingMinDist = n - k₁ + 1 := by
    simpa only [Fintype.card_fin, hfin₁] using hmds₁.hammingMinDist_eq
  have hd₂ : (TauCeti.cyclicCodeOfGenPoly n g₂ : Set (Fin n → F)).hammingMinDist = n - k₂ + 1 := by
    simpa only [Fintype.card_fin, hfin₂] using hmds₂.hammingMinDist_eq
  exact ⟨TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂,
    hcyc₁, hcyc₂, hmds₁, hmds₂, hfin₁, hfin₂, hd₁, hd₂, hinter⟩

end MDSPairs

end Papers.arxiv_2401_02077
