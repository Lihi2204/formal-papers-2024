module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evagoras Stylianou, Vladimir Sidorenko,
   Christian Deppe, Holger Boche, "Minimal Trellises for non-Degenerate and Degenerate Decoding
   of Quantum Stabilizer Codes", arXiv:2410.07897 (v1), https://arxiv.org/abs/2410.07897v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07897.PauliStabilizer
public import Papers.arxiv_2410_07897.Trellis

import Mathlib.Tactic

/-!
# Rectangularity of Group Codes and the BCJR-Wolf Minimal Trellis Construction

Formalizes Section 4 (lines 409–431, 485) and Section 4.1 (`sec:wolfnorm`, lines 439–516) of
Stylianou, Sidorenko, Deppe, and Boche (`arXiv:2410.07897v1`):
- `isRectangular_subgroup`, `isRectangular_cosetMul`, `relabelCosetEquiv`,
  `relabel_coset_isMinimal`: any subgroup code $H \le P_1^n$ (in particular $N$) and any coset
  $\rho H$ are rectangular, and coset relabeling preserves minimality, reducedness, and
  biproperness.
- `matrixSyndrome`, `partialSyndrome`, `bcjrCompleteTrellis`: the BCJR-Wolf complete
  (multi-goal) trellis constructed from an arbitrary check matrix $H \in P_1^{r \times n}$.
- `bcjrSyndromeTrellis`, `bcjrSyndromeTrellis_isMinimal`: for any check matrix $H$ and any
  reachable syndrome $\sigma$ (in particular $\sigma = 0$), the reduced BCJR-Wolf subtrellis
  is simple, reduced, biproper, presents $\{c \mid \sigma(c) = \sigma\}$, and is minimal across
  all vertex universes (with no TOF or row-independence assumption on $H$).
- `fourQubitCheckMatrix` (Example 2, `fig:BCJR` and `fig:fourqubit`): for the `[[4, 2, 2]]`
  stabilizer code, the complete trellis has layer counts `1, 4, 4, 4, 4` (`17` vertices, `52`
  edges) and the zero-syndrome trellis has layer counts `1, 4, 4, 4, 1` (`14` vertices, `40`
  edges).
-/

@[expose] public section

namespace Papers.arxiv_2410_07897

open QuantumInformation

universe u u' v

/-! ## 1. Rectangularity of Group Codes, Cosets, and Trellis Relabeling -/

section GroupCodesAndRelabeling

private lemma joinWord_lt {n : ℕ} {A : Fin n → Type v} (t : Fin (n + 1))
    (p : PrefixWord A t) (f : SuffixWord A t) {i : Fin n} (h : i.1 < t.1) :
    joinWord t p f i = p ⟨i, h⟩ := by
  change ((if h' : i.1 < t.1 then p ⟨i, h'⟩ else f ⟨i, Nat.le_of_not_lt h'⟩) : A i) = _
  split_ifs; rfl

private lemma joinWord_ge {n : ℕ} {A : Fin n → Type v} (t : Fin (n + 1))
    (p : PrefixWord A t) (f : SuffixWord A t) {i : Fin n} (h : ¬ i.1 < t.1) :
    joinWord t p f i = f ⟨i, Nat.le_of_not_lt h⟩ := by
  change ((if h' : i.1 < t.1 then p ⟨i, h'⟩ else f ⟨i, Nat.le_of_not_lt h'⟩) : A i) = _
  split_ifs; rfl

private lemma joinWord_eq_mul_inv_mul {n : ℕ} {G : Type v} [Group G] (t : Fin (n + 1))
    (a b : PrefixWord (fun _ : Fin n ↦ G) t) (c d : SuffixWord (fun _ : Fin n ↦ G) t) :
    joinWord t b d = joinWord t b c * (joinWord t a c)⁻¹ * joinWord t a d := by
  ext i
  change joinWord t b d i = joinWord t b c i * (joinWord t a c i)⁻¹ * joinWord t a d i
  by_cases h : i.1 < t.1
  · rw [joinWord_lt t b d h, joinWord_lt t b c h, joinWord_lt t a c h, joinWord_lt t a d h,
      mul_assoc, inv_mul_cancel, mul_one]
  · rw [joinWord_ge t b d h, joinWord_ge t b c h, joinWord_ge t a c h, joinWord_ge t a d h,
      mul_inv_cancel, one_mul]

/-- Any subgroup `H ≤ (Fin n → Pauli1)` is rectangular as a block code. -/
theorem isRectangular_subgroup {n : ℕ} (H : Subgroup (Fin n → Pauli1)) :
    IsRectangular (H : Set (Fin n → Pauli1)) := by
  intro t a b c d hac had hbc
  rw [SetLike.mem_coe, joinWord_eq_mul_inv_mul t a b c d]
  exact H.mul_mem (H.mul_mem hbc (H.inv_mem hac)) had

/-- Every multiplicative left coset `ρ * H` of `H ≤ (Fin n → Pauli1)` is rectangular. -/
theorem isRectangular_cosetMul {n : ℕ} (ρ : Fin n → Pauli1) (H : Subgroup (Fin n → Pauli1)) :
    IsRectangular (cosetMul ρ (H : Set (Fin n → Pauli1))) := by
  intro t a b c d hac had hbc
  rw [mem_cosetMul_iff] at hac had hbc ⊢
  obtain ⟨h₁, hh₁, h1eq⟩ := hac; obtain ⟨h₂, hh₂, h2eq⟩ := had; obtain ⟨h₃, hh₃, h3eq⟩ := hbc
  refine ⟨h₃ * h₁⁻¹ * h₂, H.mul_mem (H.mul_mem hh₃ (H.inv_mem hh₁)) hh₂, ?_⟩
  rw [joinWord_eq_mul_inv_mul t a b c d, h1eq, h2eq, h3eq, mul_inv_rev]; group

/-- The effective normalizer code `C.N_group` of any stabilizer code is rectangular. -/
theorem isRectangular_N_group {n k : ℕ} (C : StabilizerCode n k) :
    IsRectangular (C.N_group : Set (Fin n → Pauli1)) := isRectangular_subgroup C.N_group

/-- Any normalizer coset `ρ * C.N_group` of a stabilizer code is rectangular. -/
theorem isRectangular_cosetMul_N_group {n k : ℕ} (C : StabilizerCode n k) (ρ : Fin n → Pauli1) :
    IsRectangular (cosetMul ρ (C.N_group : Set (Fin n → Pauli1))) :=
  isRectangular_cosetMul ρ C.N_group

/-- Sectionwise left-multiplication equivalence on `Pauli1` shifting a trellis to coset `ρ`. -/
def relabelCosetEquiv {n : ℕ} (ρ : Fin n → Pauli1) (t : Fin n) : Pauli1 ≃ Pauli1 :=
  Equiv.mulLeft (ρ t)

@[simp] theorem relabelCosetEquiv_apply {n : ℕ} (ρ : Fin n → Pauli1) (t : Fin n) (a : Pauli1) :
    relabelCosetEquiv ρ t a = ρ t * a := rfl

@[simp] theorem relabelCosetEquiv_symm_apply {n : ℕ} (ρ : Fin n → Pauli1) (t : Fin n)
    (a : Pauli1) : (relabelCosetEquiv ρ t).symm a = (ρ t)⁻¹ * a := rfl

/-- Relabeling `T` by `relabelCosetEquiv ρ` shifts its code to `cosetMul ρ T.code`. -/
theorem relabel_coset_code {n : ℕ} (T : Trellis.{u, 0} n (fun _ ↦ Pauli1))
    (ρ : Fin n → Pauli1) :
    (T.relabel (relabelCosetEquiv ρ)).code = cosetMul ρ T.code := by
  rw [Trellis.relabel_code]; ext w
  simp only [Set.mem_image, mem_cosetMul_iff, relabelCosetEquiv_apply]
  exact ⟨fun ⟨c, hc, hwc⟩ ↦ ⟨c, hc, hwc.symm⟩, fun ⟨c, hc, hwc⟩ ↦ ⟨c, hc, hwc.symm⟩⟩

/-- Relabeling by `relabelCosetEquiv ρ` preserves `PresentsCode` up to `cosetMul ρ`. -/
theorem relabel_coset_presentsCode {n : ℕ} {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    {C : Set (Fin n → Pauli1)} (hP : T.PresentsCode C) (ρ : Fin n → Pauli1) :
    (T.relabel (relabelCosetEquiv ρ)).PresentsCode (cosetMul ρ C) :=
  ⟨(T.relabel_isSimple (relabelCosetEquiv ρ)).mpr hP.1, by rw [relabel_coset_code, hP.2]⟩

/-- Relabeling by `relabelCosetEquiv ρ` preserves `IsMinimal` from `C` to `cosetMul ρ C`. -/
theorem relabel_coset_isMinimal {n : ℕ} {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    {C : Set (Fin n → Pauli1)} (hM : T.IsMinimal C) (ρ : Fin n → Pauli1) :
    (T.relabel (relabelCosetEquiv ρ)).IsMinimal (cosetMul ρ C) := by
  refine ⟨relabel_coset_presentsCode hM.1 ρ, fun T' hP' ↦ ?_⟩
  have hP'' : (T'.relabel (relabelCosetEquiv ρ⁻¹)).PresentsCode C := by
    have h := relabel_coset_presentsCode hP' ρ⁻¹
    rwa [cosetMul_cosetMul, inv_mul_cancel,
      show cosetMul (1 : Fin n → Pauli1) C = C by ext w; simp [mem_cosetMul_iff]] at h
  simpa [T.relabel_numVertices, T'.relabel_numVertices] using hM.2 _ hP''

/-- If `T` is reduced, biproper, and presents `C`, then `T.relabel (relabelCosetEquiv ρ)` is
reduced, biproper, presents `cosetMul ρ C`, and is minimal across all vertex universes. -/
theorem relabel_coset_min_of_isReduced_isBiproper {n : ℕ}
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} {C : Set (Fin n → Pauli1)}
    (hP : T.PresentsCode C) (hR : T.IsReduced) (hB : T.IsBiproper) (ρ : Fin n → Pauli1) :
    let Tρ := T.relabel (relabelCosetEquiv ρ)
    Tρ.PresentsCode (cosetMul ρ C) ∧ Tρ.IsReduced ∧ Tρ.IsBiproper ∧
      Tρ.IsMinimal (cosetMul ρ C) ∧
      ∀ (T' : Trellis.{u', 0} n (fun _ ↦ Pauli1)), T'.PresentsCode (cosetMul ρ C) →
        (∀ t, Fintype.card (Tρ.V t) ≤ Fintype.card (T'.V t)) ∧
        Tρ.numVertices ≤ T'.numVertices ∧
        (∀ t, (Tρ.E t).card ≤ (T'.E t).card) ∧ Tρ.numEdges ≤ T'.numEdges ∧
        (T'.IsReduced → Tρ.edgeVertexDiff ≤ T'.edgeVertexDiff) := by
  have hPρ := relabel_coset_presentsCode hP ρ
  have hRρ := (T.relabel_isReduced (relabelCosetEquiv ρ)).mpr hR
  have hBρ := (T.relabel_isBiproper (relabelCosetEquiv ρ)).mpr hB
  have hminU := (min_of_isReduced_isBiproper.{u, u, 0} hPρ hRρ hBρ).2
  have hmin := (min_of_isReduced_isBiproper.{u, u', 0} hPρ hRρ hBρ).2
  exact ⟨hPρ, hRρ, hBρ, ⟨hPρ, fun T' hT' ↦ (hminU T' hT').2.1⟩, hmin⟩

/-- Coset relabeling of a minimal reduced biproper trellis presenting `C.N_group` yields a
minimal reduced biproper trellis presenting `cosetMul ρ C.N_group`. -/
theorem relabel_coset_N_group_isMinimal {n k : ℕ} (C : StabilizerCode n k)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hP : T.PresentsCode (C.N_group : Set (Fin n → Pauli1)))
    (hR : T.IsReduced) (hB : T.IsBiproper) (ρ : Fin n → Pauli1) :
    (T.relabel (relabelCosetEquiv ρ)).IsReduced ∧
      (T.relabel (relabelCosetEquiv ρ)).IsBiproper ∧
      (T.relabel (relabelCosetEquiv ρ)).PresentsCode (cosetMul ρ (C.N_group : Set _)) ∧
      (T.relabel (relabelCosetEquiv ρ)).IsMinimal (cosetMul ρ (C.N_group : Set _)) := by
  have h := relabel_coset_min_of_isReduced_isBiproper.{u, 0} hP hR hB ρ
  exact ⟨h.2.1, h.2.2.1, h.1, h.2.2.2.1⟩

end GroupCodesAndRelabeling

/-! ## 2. Check Matrix, Partial Syndrome, and the Complete BCJR-Wolf Trellis -/

section BCJRWolfConstruction

private lemma pauli1Inner_def (a b : Pauli1) :
    pauli1Inner a b = if a ≠ b ∧ a ≠ Pauli1.I ∧ b ≠ Pauli1.I then 1 else 0 := rfl
@[simp] private lemma pauli1Inner_one_left (b : Pauli1) : pauli1Inner 1 b = 0 := by
  cases b <;> rfl
@[simp] private lemma pauli1Inner_one_right (a : Pauli1) : pauli1Inner a 1 = 0 := by
  cases a <;> rfl
private lemma pauli1Inner_comm (a b : Pauli1) : pauli1Inner a b = pauli1Inner b a := by
  cases a <;> cases b <;> rfl
private lemma pauliInner_apply {n : ℕ} (a b : Fin n → Pauli1) :
    pauliInner a b = ∑ i : Fin n, pauli1Inner (a i) (b i) := rfl
private lemma prefixWord_apply {n : ℕ} {A : Fin n → Type v} (t : Fin (n + 1))
    (c : (i : Fin n) → A i) (i : {i : Fin n // i.1 < t.1}) : prefixWord t c i = c i.1 := rfl
private lemma snocPrefix_pauli_self {n : ℕ} (t : Fin n)
    (p : PrefixWord (fun _ ↦ Pauli1) t.castSucc) (a : Pauli1) :
    snocPrefix t p a ⟨t, Nat.lt_succ_self t.1⟩ = a := by
  change (if h : t = t then cast (congrArg (fun _ ↦ Pauli1) h.symm) a else _) = a
  split_ifs with h
  · rfl
  · exact absurd rfl h
private lemma snocPrefix_pauli_lt {n : ℕ} (t : Fin n)
    (p : PrefixWord (fun _ ↦ Pauli1) t.castSucc) (a : Pauli1) {i : Fin n} (hi : i.1 < t.1) :
    snocPrefix t p a ⟨i, Nat.lt_trans hi (Nat.lt_succ_self t.1)⟩ = p ⟨i, hi⟩ := by
  let c : Fin n → Pauli1 := fun j ↦ if hj : j.1 < t.1 then p ⟨j, hj⟩ else a
  have hp : prefixWord t.castSucc c = p := funext fun j ↦ by
    rw [prefixWord_apply]; dsimp only [c]; split_ifs with h; exacts [rfl, absurd j.2 h]
  have ha : c t = a := by
    dsimp only [c]; split_ifs with h; exacts [absurd h (Nat.lt_irrefl _), rfl]
  have hs : snocPrefix t p a = prefixWord t.succ c := by rw [← hp, ← ha, snocPrefix_prefixWord]
  rw [hs, prefixWord_apply]; dsimp only [c]; split_ifs; rfl
private lemma zmod2_add_eq_zero_iff {a b : ZMod 2} : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

/-- Syndrome vector `σ(c) = c * H^T ∈ (Fin r → ZMod 2)` with respect to check matrix `H`. -/
def matrixSyndrome {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1) (c : Fin n → Pauli1) :
    Fin r → ZMod 2 := fun j ↦ pauliInner (H j) c

@[simp] theorem matrixSyndrome_apply {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (c : Fin n → Pauli1) (j : Fin r) : matrixSyndrome H c j = pauliInner (H j) c := rfl

@[simp] theorem matrixSyndrome_one {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1) :
    matrixSyndrome H 1 = 0 := by ext j; simp [pauliInner_one_right]

@[simp] theorem matrixSyndrome_mul {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (c₁ c₂ : Fin n → Pauli1) :
    matrixSyndrome H (c₁ * c₂) = matrixSyndrome H c₁ + matrixSyndrome H c₂ := by
  ext j; simp [pauliInner_mul_right]

/-- Two words share the same syndrome wrt `H` iff their product has syndrome `0`. -/
theorem matrixSyndrome_eq_iff {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (c₁ c₂ : Fin n → Pauli1) :
    matrixSyndrome H c₁ = matrixSyndrome H c₂ ↔ matrixSyndrome H (c₁ * c₂) = 0 := by
  rw [matrixSyndrome_mul]
  refine ⟨fun h ↦ by rw [h]; ext j; exact CharTwo.add_self_eq_zero _,
    fun h ↦ funext fun j ↦ zmod2_add_eq_zero_iff.mp (congrFun h j)⟩

/-- A syndrome fiber `{c | matrixSyndrome H c = σ}` with representative `ρ` equals
`cosetMul ρ {c | matrixSyndrome H c = 0}`. -/
theorem setOf_matrixSyndrome_eq_cosetMul {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    {ρ : Fin n → Pauli1} {σ : Fin r → ZMod 2} (hρ : matrixSyndrome H ρ = σ) :
    {c | matrixSyndrome H c = σ} = cosetMul ρ {c | matrixSyndrome H c = 0} := by
  ext c; simp only [Set.mem_ofPred_eq, mem_cosetMul_iff, ← hρ]
  refine ⟨fun hc ↦ ⟨ρ * c, (matrixSyndrome_eq_iff H ρ c).mp hc.symm,
      by rw [← mul_assoc, mul_self_effective, one_mul]⟩,
    fun ⟨h, hh, hc⟩ ↦ by rw [hc, matrixSyndrome_mul, hh, add_zero]⟩

/-- For a stabilizer code `C`, `matrixSyndrome (Matrix.of C.effGen) = C.syndrome` and its
zero-syndrome set is `C.N_group`. -/
theorem matrixSyndrome_eq_stabilizer_syndrome {n k : ℕ} (C : StabilizerCode n k) :
    let H : Matrix (Fin (n - k)) (Fin n) Pauli1 := Matrix.of C.effGen
    matrixSyndrome H = C.syndrome ∧
      {c | matrixSyndrome H c = 0} = (C.N_group : Set (Fin n → Pauli1)) := by
  refine ⟨funext fun c ↦ funext fun j ↦ (congrFun (C.syndrome_def c) j).symm, ?_⟩
  ext c; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, ← C.syndrome_eq_zero_iff_mem_N_group]
  exact Iff.of_eq (congrArg (fun f ↦ f c = 0)
    (funext fun d ↦ funext fun j ↦ (congrFun (C.syndrome_def d) j).symm))

/-- Partial syndrome `σ_t(p) = ∑_{i < t} p_i * h_i ∈ (Fin r → ZMod 2)` at cut `t`. -/
def partialSyndrome {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1) (t : Fin (n + 1))
    (p : PrefixWord (fun _ ↦ Pauli1) t) : Fin r → ZMod 2 :=
  fun j ↦ ∑ i : {i : Fin n // i.1 < t.1}, pauli1Inner (p i) (H j i.1)

@[simp] theorem partialSyndrome_apply {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (t : Fin (n + 1)) (p : PrefixWord (fun _ ↦ Pauli1) t) (j : Fin r) :
    partialSyndrome H t p j = ∑ i : {i : Fin n // i.1 < t.1}, pauli1Inner (p i) (H j i.1) := rfl

@[simp] theorem partialSyndrome_zero {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (p : PrefixWord (fun _ ↦ Pauli1) 0) : partialSyndrome H 0 p = 0 :=
  funext fun _ ↦ Fintype.sum_eq_zero _ fun i ↦ absurd i.2 (by simp)

/-- Appending symbol `a` at step `t` adds column `a * h_t` to the partial syndrome. -/
theorem partialSyndrome_snocPrefix {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (t : Fin n) (p : PrefixWord (fun _ ↦ Pauli1) t.castSucc) (a : Pauli1) :
    partialSyndrome H t.succ (snocPrefix t p a) =
      partialSyndrome H t.castSucc p + fun j ↦ pauli1Inner a (H j t) := by
  let e : Option {i : Fin n // i.1 < t.1} ≃ {i : Fin n // i.1 < t.succ.1} :=
    { toFun := fun
        | none => ⟨t, Nat.lt_succ_self t.1⟩
        | some i => ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self t.1)⟩
      invFun := fun i ↦ if h : i.1.1 < t.1 then some ⟨i.1, h⟩ else none
      left_inv := fun | none => by simp | some i => by simp [i.2]
      right_inv := fun i ↦ by
        by_cases h : i.1.1 < t.1
        · simp [h]
        · ext; have hi := i.2; simp only [h, ↓reduceDIte, Fin.val_succ] at hi ⊢; omega }
  ext j
  rw [Pi.add_apply, partialSyndrome_apply, partialSyndrome_apply,
    ← Fintype.sum_equiv e (fun x ↦ pauli1Inner (snocPrefix t p a (e x)) (H j (e x).1))
      (fun i ↦ pauli1Inner (snocPrefix t p a i) (H j i.1)) fun _ ↦ rfl,
    Fintype.sum_option, add_comm]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ congrArg (fun x ↦ pauli1Inner x _)
      (snocPrefix_pauli_lt t p a i.2))
    (congrArg (fun x ↦ pauli1Inner x _) (snocPrefix_pauli_self t p a))

/-- At `t = n`, the partial syndrome of `w` equals `matrixSyndrome H w`. -/
theorem partialSyndrome_last {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1) (w : Fin n → Pauli1) :
    partialSyndrome H (Fin.last n) (prefixWord (Fin.last n) w) = matrixSyndrome H w := by
  let e : {i : Fin n // i.1 < (Fin.last n).1} ≃ Fin n :=
    ⟨Subtype.val, fun i ↦ ⟨i, i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  ext j; rw [partialSyndrome_apply, matrixSyndrome_apply, pauliInner_apply]
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_; rw [prefixWord_apply, pauli1Inner_comm]; rfl

/-- Partial syndrome of the all-identity prefix word is `0`. -/
@[simp] theorem partialSyndrome_one {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (t : Fin (n + 1)) : partialSyndrome H t (prefixWord t 1) = 0 :=
  funext fun _ ↦ Fintype.sum_eq_zero _ fun _ ↦ by
    rw [prefixWord_apply]; exact pauli1Inner_one_left _

/-- The complete (multi-goal) BCJR-Wolf trellis constructed by Algorithm 1 from `H`.
Vertices at depth `t` are reachable partial syndromes `s ∈ F_2^r`; edges at section `t` connect
`u` to `v` with label `a` whenever `v = u + (a * h_t)`. -/
noncomputable def bcjrCompleteTrellis {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1) :
    Trellis.{0, 0} n (fun _ ↦ Pauli1) where
  V t := { s : Fin r → ZMod 2 //
    ∃ p : PrefixWord (fun _ ↦ Pauli1) t, partialSyndrome H t p = s }
  fintypeV _ := @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  decEqV _ := Classical.decEq _
  E t := @Finset.filter _ (fun e ↦ e.2.1.1 = e.1.1 + fun j ↦ pauli1Inner e.2.2 (H j t))
    inferInstance (@Finset.univ _ (@instFintypeProd _ _
      (@Subtype.fintype _ _ (Classical.decPred _) inferInstance)
      (@instFintypeProd _ _ (@Subtype.fintype _ _ (Classical.decPred _) inferInstance)
        inferInstance)))

@[simp] theorem mem_bcjrCompleteTrellis_E {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    {t : Fin n} {u : (bcjrCompleteTrellis H).V t.castSucc}
    {v : (bcjrCompleteTrellis H).V t.succ} {a : Pauli1} :
    (u, v, a) ∈ (bcjrCompleteTrellis H).E t ↔
      v.1 = u.1 + fun j ↦ pauli1Inner a (H j t) :=
  Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- The complete BCJR-Wolf trellis has a single root vertex `0` at depth `0`. -/
theorem bcjrCompleteTrellis_isRooted {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1) :
    Fintype.card ((bcjrCompleteTrellis H).V 0) = 1 :=
  Fintype.card_eq_one_iff.mpr
    ⟨⟨0, prefixWord 0 1, partialSyndrome_zero H _⟩,
      fun ⟨_, p, hp⟩ ↦ Subtype.ext (hp.symm.trans (partialSyndrome_zero H p))⟩

/-- The complete BCJR-Wolf trellis is right-proper. -/
theorem bcjrCompleteTrellis_isRightProper {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1) :
    (bcjrCompleteTrellis H).IsRightProper := fun t _ w₁ w₂ a h1 h2 ↦ by
  rw [mem_bcjrCompleteTrellis_E] at h1 h2; exact Subtype.ext (h1.trans h2.symm)

/-- The complete BCJR-Wolf trellis is left-proper. -/
theorem bcjrCompleteTrellis_isLeftProper {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1) :
    (bcjrCompleteTrellis H).IsLeftProper := fun t u₁ u₂ _ a h1 h2 ↦ by
  rw [mem_bcjrCompleteTrellis_E] at h1 h2; exact Subtype.ext (add_right_cancel (h1.symm.trans h2))

/-- The complete BCJR-Wolf trellis is biproper. -/
theorem bcjrCompleteTrellis_isBiproper {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1) :
    (bcjrCompleteTrellis H).IsBiproper :=
  ⟨bcjrCompleteTrellis_isRightProper H, bcjrCompleteTrellis_isLeftProper H⟩

/-- Every path in `bcjrCompleteTrellis H` passes through its partial syndrome at every depth. -/
theorem bcjrCompleteTrellis_path_verts {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (p : (bcjrCompleteTrellis H).Path) (t : Fin (n + 1)) :
    (p.verts t).1 = partialSyndrome H t (prefixWord t p.word) := by
  refine Fin.induction ?_ (fun s ih ↦ ?_) t
  · obtain ⟨q, hq⟩ := (p.verts 0).2; rw [← hq, partialSyndrome_zero, partialSyndrome_zero]
  · have he := (mem_bcjrCompleteTrellis_E H).mp (p.edge_mem s)
    rw [he, ih, ← snocPrefix_prefixWord s p.word, partialSyndrome_snocPrefix]

/-- Every path `p` in `bcjrCompleteTrellis H` terminates at `matrixSyndrome H p.word`. -/
theorem bcjrCompleteTrellis_path_last {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (p : (bcjrCompleteTrellis H).Path) :
    (p.verts (Fin.last n)).1 = matrixSyndrome H p.word :=
  (bcjrCompleteTrellis_path_verts H p (Fin.last n)).trans (partialSyndrome_last H p.word)

/-- The canonical path in `bcjrCompleteTrellis H` realizing word `w : Fin n → Pauli1`. -/
noncomputable def bcjrCompletePathOfWord {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (w : Fin n → Pauli1) : (bcjrCompleteTrellis H).Path where
  verts t := ⟨partialSyndrome H t (prefixWord t w), ⟨prefixWord t w, rfl⟩⟩
  word := w
  edge_mem t := (mem_bcjrCompleteTrellis_E H).mpr (by
    change partialSyndrome H t.succ (prefixWord t.succ w) =
      partialSyndrome H t.castSucc (prefixWord t.castSucc w) + fun j ↦ pauli1Inner (w t) (H j t)
    rw [← snocPrefix_prefixWord t w, partialSyndrome_snocPrefix])

@[simp] theorem bcjrCompletePathOfWord_word {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (w : Fin n → Pauli1) : (bcjrCompletePathOfWord H w).word = w := rfl

@[simp] theorem bcjrCompletePathOfWord_verts {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (w : Fin n → Pauli1) (t : Fin (n + 1)) :
    ((bcjrCompletePathOfWord H w).verts t).1 = partialSyndrome H t (prefixWord t w) := rfl

/-- Characterization of paths in `bcjrCompleteTrellis H`: every path tracks partial syndromes
and ends at `matrixSyndrome H p.word`, and each word `w` determines a unique path. -/
theorem bcjrCompleteTrellis_paths {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1) :
    (∀ (p : (bcjrCompleteTrellis H).Path) (t : Fin (n + 1)),
      (p.verts t).1 = partialSyndrome H t (prefixWord t p.word)) ∧
      (∀ p : (bcjrCompleteTrellis H).Path,
        (p.verts (Fin.last n)).1 = matrixSyndrome H p.word) ∧
      (∀ w : Fin n → Pauli1, ∃! p : (bcjrCompleteTrellis H).Path, p.word = w) := by
  refine ⟨bcjrCompleteTrellis_path_verts H, bcjrCompleteTrellis_path_last H, fun w ↦
    ⟨bcjrCompletePathOfWord H w, rfl, fun q hqw ↦ ?_⟩⟩
  ext t
  · exact Subtype.ext ((bcjrCompleteTrellis_path_verts H q t).trans
      (congrArg (fun x ↦ partialSyndrome H t (prefixWord t x)) hqw))
  · exact congr_fun hqw t

/-- The complete BCJR-Wolf trellis is one-to-one and reduced, and presents all of `P_1^n`. -/
theorem bcjrCompleteTrellis_props {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1) :
    (bcjrCompleteTrellis H).IsOneToOne ∧
      (bcjrCompleteTrellis H).IsReduced ∧ (bcjrCompleteTrellis H).code = Set.univ := by
  refine ⟨fun p₁ p₂ hw ↦ ?_, fun t ⟨_, p, hp⟩ ↦ ?_, ?_⟩
  · ext t
    · exact Subtype.ext ((bcjrCompleteTrellis_path_verts H p₁ t).trans
        ((congrArg (fun x ↦ partialSyndrome H t (prefixWord t x)) hw).trans
          (bcjrCompleteTrellis_path_verts H p₂ t).symm))
    · exact congr_fun hw t
  · refine ⟨bcjrCompletePathOfWord H (joinWord t p (suffixWord t 1)), Subtype.ext ?_⟩
    rw [bcjrCompletePathOfWord_verts, prefix_join, hp]
  · ext w; simp only [Trellis.mem_code_iff, Set.mem_univ, iff_true]
    exact ⟨bcjrCompletePathOfWord H w, rfl⟩

/-- The goal layer of `bcjrCompleteTrellis H` bijects onto `Set.range (matrixSyndrome H)`. -/
noncomputable def bcjrCompleteTrellisLastEquiv {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1) :
    (bcjrCompleteTrellis H).V (Fin.last n) ≃ Set.range (matrixSyndrome H) where
  toFun v := ⟨v.1, by
    obtain ⟨p, hp⟩ := v.2
    let w := joinWord (Fin.last n) p (suffixWord (Fin.last n) 1)
    exact ⟨w, by rw [← partialSyndrome_last,
      show prefixWord (Fin.last n) w = p from prefix_join _ _ _, hp]⟩⟩
  invFun s := ⟨s.1, let ⟨w, hw⟩ := s.2; ⟨prefixWord (Fin.last n) w,
    (partialSyndrome_last H w).trans hw⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- For an `[[n, k]]` stabilizer code with check matrix `Matrix.of C.effGen`, the complete
BCJR-Wolf trellis has `2 ^ (n - k)` goal vertices. -/
theorem bcjrCompleteTrellis_stabilizer_goal_card {n k : ℕ} (C : StabilizerCode n k) :
    Fintype.card ((bcjrCompleteTrellis (Matrix.of C.effGen)).V (Fin.last n)) = 2 ^ (n - k) := by
  have hrange : Set.range (matrixSyndrome (Matrix.of C.effGen)) = Set.univ := by
    rw [(matrixSyndrome_eq_stabilizer_syndrome C).1]; exact C.syndrome_surjective.range_eq
  rw [Fintype.card_congr (bcjrCompleteTrellisLastEquiv (Matrix.of C.effGen)),
    ← Nat.card_eq_fintype_card, hrange, Nat.card_eq_fintype_card, Fintype.card_setUniv,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

end BCJRWolfConstruction

/-! ## 3. Reduced Target-Syndrome Subtrellis and Minimality Theorem -/

section SyndromeSubtrellis

/-- Target-syndrome reduced BCJR-Wolf subtrellis for `σ : Fin r → ZMod 2`, retaining only
vertices of `bcjrCompleteTrellis H` lying on paths ending at `σ` and induced edges. -/
noncomputable def bcjrSyndromeTrellis {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (σ : Fin r → ZMod 2) : Trellis.{0, 0} n (fun _ ↦ Pauli1) where
  V t := { v : (bcjrCompleteTrellis H).V t //
    ∃ q : (bcjrCompleteTrellis H).Path, q.verts t = v ∧ (q.verts (Fin.last n)).1 = σ }
  fintypeV _ := @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  decEqV _ := Classical.decEq _
  E t := @Finset.filter _ (fun e ↦ (e.1.1, e.2.1.1, e.2.2) ∈ (bcjrCompleteTrellis H).E t)
    inferInstance (@Finset.univ _ (@instFintypeProd _ _
      (@Subtype.fintype _ _ (Classical.decPred _) inferInstance)
      (@instFintypeProd _ _ (@Subtype.fintype _ _ (Classical.decPred _) inferInstance)
        inferInstance)))

@[simp] theorem mem_bcjrSyndromeTrellis_E {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (σ : Fin r → ZMod 2) {t : Fin n}
    {u : (bcjrSyndromeTrellis H σ).V t.castSucc}
    {v : (bcjrSyndromeTrellis H σ).V t.succ} {a : Pauli1} :
    (u, v, a) ∈ (bcjrSyndromeTrellis H σ).E t ↔
      (u.1, v.1, a) ∈ (bcjrCompleteTrellis H).E t :=
  Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

private def bcjrSyndromePathToComplete {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (σ : Fin r → ZMod 2) (p : (bcjrSyndromeTrellis H σ).Path) :
    (bcjrCompleteTrellis H).Path where
  verts t := (p.verts t).1
  word := p.word
  edge_mem t := (mem_bcjrSyndromeTrellis_E H σ).mp (p.edge_mem t)

private lemma bcjrSyndromePath_last {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (σ : Fin r → ZMod 2) (p : (bcjrSyndromeTrellis H σ).Path) :
    matrixSyndrome H p.word = σ := by
  obtain ⟨q, hqv, hqσ⟩ := (p.verts (Fin.last n)).2
  have h1 : ((bcjrSyndromePathToComplete H σ p).verts (Fin.last n)).1 = σ := by
    change ((p.verts (Fin.last n)).1).1 = σ; rw [← hqv, hqσ]
  exact (bcjrCompleteTrellis_path_last H (bcjrSyndromePathToComplete H σ p)).symm.trans h1

private noncomputable def bcjrSyndromePathOfWord {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (σ : Fin r → ZMod 2) (w : Fin n → Pauli1) (hw : matrixSyndrome H w = σ) :
    (bcjrSyndromeTrellis H σ).Path where
  verts t := ⟨(bcjrCompletePathOfWord H w).verts t, bcjrCompletePathOfWord H w, rfl, by
    rw [bcjrCompleteTrellis_path_last, bcjrCompletePathOfWord_word, hw]⟩
  word := w
  edge_mem t := (mem_bcjrSyndromeTrellis_E H σ).mpr ((bcjrCompletePathOfWord H w).edge_mem t)

/-- The code presented by `bcjrSyndromeTrellis H σ` is `{c | matrixSyndrome H c = σ}`. -/
theorem bcjrSyndromeTrellis_code {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (σ : Fin r → ZMod 2) :
    (bcjrSyndromeTrellis H σ).code = {c | matrixSyndrome H c = σ} := by
  ext c; rw [Trellis.mem_code_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ bcjrSyndromePath_last H σ p,
    fun hc ↦ ⟨bcjrSyndromePathOfWord H σ c hc, rfl⟩⟩

/-- `bcjrSyndromeTrellis H σ` is reduced for every `H` and `σ`. -/
theorem bcjrSyndromeTrellis_isReduced {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (σ : Fin r → ZMod 2) : (bcjrSyndromeTrellis H σ).IsReduced := fun _ v ↦
  let ⟨q, hqt, hqσ⟩ := v.2
  ⟨⟨fun s ↦ ⟨q.verts s, q, rfl, hqσ⟩, q.word,
    fun s ↦ (mem_bcjrSyndromeTrellis_E H σ).mpr (q.edge_mem s)⟩, Subtype.ext hqt⟩

/-- `bcjrSyndromeTrellis H σ` is biproper for every `H` and `σ`. -/
theorem bcjrSyndromeTrellis_isBiproper {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    (σ : Fin r → ZMod 2) : (bcjrSyndromeTrellis H σ).IsBiproper := by
  refine ⟨fun t v w₁ w₂ a h1 h2 ↦ ?_, fun t u₁ u₂ v a h1 h2 ↦ ?_⟩
  · rw [mem_bcjrSyndromeTrellis_E] at h1 h2
    exact Subtype.ext (bcjrCompleteTrellis_isRightProper H t v.1 w₁.1 w₂.1 a h1 h2)
  · rw [mem_bcjrSyndromeTrellis_E] at h1 h2
    exact Subtype.ext (bcjrCompleteTrellis_isLeftProper H t u₁.1 u₂.1 v.1 a h1 h2)

/-- For any reachable syndrome `σ`, `bcjrSyndromeTrellis H σ` is simple and presents
`{c | matrixSyndrome H c = σ}`. -/
theorem bcjrSyndromeTrellis_presentsCode {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    {σ : Fin r → ZMod 2} (hσ : ∃ w, matrixSyndrome H w = σ) :
    (bcjrSyndromeTrellis H σ).IsSimple ∧
      (bcjrSyndromeTrellis H σ).PresentsCode {c | matrixSyndrome H c = σ} := by
  obtain ⟨w, hw⟩ := hσ
  let p0 := bcjrSyndromePathOfWord H σ w hw
  have hS0 : Fintype.card ((bcjrSyndromeTrellis H σ).V 0) = 1 := by
    have hsub : Subsingleton ((bcjrCompleteTrellis H).V 0) :=
      Fintype.card_le_one_iff_subsingleton.mp (bcjrCompleteTrellis_isRooted H).le
    exact Fintype.card_eq_one_iff.mpr ⟨p0.verts 0, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  have hSn : Fintype.card ((bcjrSyndromeTrellis H σ).V (Fin.last n)) = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨p0.verts (Fin.last n), fun v ↦ ?_⟩
    obtain ⟨q₁, hq₁, hσ₁⟩ := v.2; obtain ⟨q₂, hq₂, hσ₂⟩ := (p0.verts (Fin.last n)).2
    exact Subtype.ext (Subtype.ext (by rw [← hq₁, hσ₁, ← hq₂, hσ₂]))
  exact ⟨⟨hS0, hSn⟩, ⟨hS0, hSn⟩, bcjrSyndromeTrellis_code H σ⟩

/-- **BCJR-Wolf Minimality Theorem** (§4.1): for *any* check matrix `H : Matrix (Fin r) (Fin n)
Pauli1` (without TOF or row-independence assumptions) and any reachable syndrome `σ`,
`bcjrSyndromeTrellis H σ` is simple, reduced, biproper, one-to-one, presents
`{c | matrixSyndrome H c = σ}`, is minimal in `Trellis.{0, 0}`, and minimizes layerwise/total
vertices, section/total edges, and cyclic rank across all vertex universes `u'`. -/
theorem bcjrSyndromeTrellis_isMinimal {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1)
    {σ : Fin r → ZMod 2} (hσ : ∃ w, matrixSyndrome H w = σ) :
    let T := bcjrSyndromeTrellis H σ
    let C : Set (Fin n → Pauli1) := {c | matrixSyndrome H c = σ}
    T.IsSimple ∧ T.IsReduced ∧ T.IsBiproper ∧ T.IsOneToOne ∧
      T.PresentsCode C ∧ T.IsMinimal C ∧
      (∀ (T' : Trellis.{u', 0} n (fun _ ↦ Pauli1)), T'.PresentsCode C →
        (∀ t, Fintype.card (T.V t) ≤ Fintype.card (T'.V t)) ∧ T.numVertices ≤ T'.numVertices ∧
        (∀ t, (T.E t).card ≤ (T'.E t).card) ∧ T.numEdges ≤ T'.numEdges ∧
        (T'.IsReduced → T.edgeVertexDiff ≤ T'.edgeVertexDiff)) := by
  obtain ⟨hS, hP⟩ := bcjrSyndromeTrellis_presentsCode H hσ
  have hR := bcjrSyndromeTrellis_isReduced H σ
  have hB := bcjrSyndromeTrellis_isBiproper H σ
  obtain ⟨h1to1, hmin0⟩ := min_of_isReduced_isBiproper.{0, 0, 0} hP hR hB
  have hmin := (min_of_isReduced_isBiproper.{0, u', 0} hP hR hB).2
  exact ⟨hS, hR, hB, h1to1, hP, ⟨hP, fun T' hT' ↦ (hmin0 T' hT').2.1⟩, hmin⟩

/-- Lifting `bcjrSyndromeTrellis H σ` to any vertex universe `u` yields a minimal trellis
presenting `{c | matrixSyndrome H c = σ}`, unique up to `TrellisIso` across all universes. -/
theorem bcjrSyndromeTrellis_liftFin_isMinimal {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) Pauli1) {σ : Fin r → ZMod 2} (hσ : ∃ w, matrixSyndrome H w = σ) :
    let T : Trellis.{u, 0} n (fun _ ↦ Pauli1) := (bcjrSyndromeTrellis H σ).liftFin
    let C : Set (Fin n → Pauli1) := {c | matrixSyndrome H c = σ}
    T.IsMinimal C ∧
      ∀ (T' : Trellis.{u', 0} n (fun _ ↦ Pauli1)), T'.IsMinimal C → Nonempty (TrellisIso T T') := by
  have hne : ({c | matrixSyndrome H c = σ} : Set (Fin n → Pauli1)).Nonempty := hσ
  obtain ⟨_, hP⟩ := bcjrSyndromeTrellis_presentsCode H hσ
  let e : TrellisIso (bcjrSyndromeTrellis H σ)
    ((bcjrSyndromeTrellis H σ).liftFin : Trellis.{u, 0} n (fun _ ↦ Pauli1)) :=
    (bcjrSyndromeTrellis H σ).liftFinIso
  have hmain := (th2Ksch_equiv_and_unique.{u, u', 0} hne).2
    (bcjrSyndromeTrellis H σ).liftFin (e.presentsCode_iff.mp hP)
    (e.isReduced_iff.mp (bcjrSyndromeTrellis_isReduced H σ))
    (e.isBiproper_iff.mp (bcjrSyndromeTrellis_isBiproper H σ))
  exact ⟨hmain.1, hmain.2.2⟩

/-- Unconditional minimality of `bcjrSyndromeTrellis H 0` for `{c | matrixSyndrome H c = 0}`. -/
theorem bcjrSyndromeTrellis_zero_isMinimal {r n : ℕ} (H : Matrix (Fin r) (Fin n) Pauli1) :
    (bcjrSyndromeTrellis H 0).IsMinimal {c | matrixSyndrome H c = 0} :=
  (bcjrSyndromeTrellis_isMinimal.{0} H ⟨1, matrixSyndrome_one H⟩).2.2.2.2.2.1

/-- For any stabilizer code `C` and any check matrix `H` defining `C.N_group`,
`bcjrSyndromeTrellis H 0` is minimal for `C.N_group` across all vertex universes. -/
theorem bcjrSyndromeTrellis_stabilizer_isMinimal {n k r : ℕ} (C : StabilizerCode n k)
    (H : Matrix (Fin r) (Fin n) Pauli1)
    (hH : {c | matrixSyndrome H c = 0} = (C.N_group : Set (Fin n → Pauli1))) :
    let T := bcjrSyndromeTrellis H 0
    T.IsSimple ∧ T.IsReduced ∧ T.IsBiproper ∧
      T.PresentsCode (C.N_group : Set (Fin n → Pauli1)) ∧
      T.IsMinimal (C.N_group : Set (Fin n → Pauli1)) ∧
      ∀ (T' : Trellis.{u', 0} n (fun _ ↦ Pauli1)),
        T'.PresentsCode (C.N_group : Set (Fin n → Pauli1)) →
          (∀ t, Fintype.card (T.V t) ≤ Fintype.card (T'.V t)) ∧ T.numVertices ≤ T'.numVertices ∧
          (∀ t, (T.E t).card ≤ (T'.E t).card) ∧ T.numEdges ≤ T'.numEdges ∧
          (T'.IsReduced → T.edgeVertexDiff ≤ T'.edgeVertexDiff) := by
  have hm := bcjrSyndromeTrellis_isMinimal.{u'} H ⟨1, matrixSyndrome_one H⟩; rw [hH] at hm
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩

/-- Relabeling `bcjrSyndromeTrellis H 0` by `ρ` produces a minimal reduced biproper trellis for
`{c | matrixSyndrome H c = matrixSyndrome H ρ}`, isomorphic to
`bcjrSyndromeTrellis H (matrixSyndrome H ρ)`. -/
theorem bcjrSyndromeTrellis_relabel_coset_isMinimal {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) Pauli1) (ρ : Fin n → Pauli1) :
    let Tρ := (bcjrSyndromeTrellis H 0).relabel (relabelCosetEquiv ρ)
    let Cσ : Set (Fin n → Pauli1) := {c | matrixSyndrome H c = matrixSyndrome H ρ}
    Tρ.PresentsCode Cσ ∧ Tρ.IsReduced ∧ Tρ.IsBiproper ∧ Tρ.IsMinimal Cσ ∧
      Nonempty (TrellisIso Tρ (bcjrSyndromeTrellis H (matrixSyndrome H ρ))) := by
  have h0 := bcjrSyndromeTrellis_isMinimal.{0} H ⟨1, matrixSyndrome_one H⟩
  have hrel := relabel_coset_min_of_isReduced_isBiproper.{0, 0} h0.2.2.2.2.1 h0.2.1 h0.2.2.1 ρ
  rw [(setOf_matrixSyndrome_eq_cosetMul H rfl).symm] at hrel
  have hσ_min := (bcjrSyndromeTrellis_isMinimal.{0} H ⟨ρ, rfl⟩).2.2.2.2.2.1
  have hiso := ((th2Ksch_equiv_and_unique.{0, 0, 0} (⟨ρ, rfl⟩ :
    ({c | matrixSyndrome H c = matrixSyndrome H ρ} : Set _).Nonempty)).2
    _ hrel.1 hrel.2.1 hrel.2.2.1).2.2 _ hσ_min
  exact ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hiso⟩

end SyndromeSubtrellis

/-! ## 4. Example 2: The `[[4, 2, 2]]` Stabilizer Code (`fig:BCJR` and `fig:fourqubit`) -/

section FourQubitExample

/-- Parity-check matrix of the `[[4, 2, 2]]` code with rows `XXXX` and `ZZZZ`. -/
def fourQubitCheckMatrix : Matrix (Fin 2) (Fin 4) Pauli1 :=
  ![![.X, .X, .X, .X], ![.Z, .Z, .Z, .Z]]

private lemma fourQubitCode_effGen_zero : fourQubitCode.effGen 0 = fun _ ↦ Pauli1.X := by
  change effOfPauli (equivPauliQubitGroup 4 (0, fun _ ↦ true, fun _ ↦ false)) = _
  rw [show (equivPauliQubitGroup 4 (0, fun _ ↦ true, fun _ ↦ false) : ↥(pauliQubitGroup 4)) =
    ⟨pauliNUnitary 0 (fun _ ↦ true) (fun _ ↦ false), pauliNUnitary_mem_pauliQubitGroup _ _ _⟩
    from Subtype.ext (equivPauliQubitGroup_apply _), effOfPauli_pauliNUnitary]
  ext i; rfl

private lemma fourQubitCode_effGen_one : fourQubitCode.effGen 1 = fun _ ↦ Pauli1.Z := by
  change effOfPauli (equivPauliQubitGroup 4 (0, fun _ ↦ false, fun _ ↦ true)) = _
  rw [show (equivPauliQubitGroup 4 (0, fun _ ↦ false, fun _ ↦ true) : ↥(pauliQubitGroup 4)) =
    ⟨pauliNUnitary 0 (fun _ ↦ false) (fun _ ↦ true), pauliNUnitary_mem_pauliQubitGroup _ _ _⟩
    from Subtype.ext (equivPauliQubitGroup_apply _), effOfPauli_pauliNUnitary]
  ext i; rfl

/-- `matrixSyndrome fourQubitCheckMatrix` equals `fourQubitCode.syndrome`. -/
theorem matrixSyndrome_fourQubitCheckMatrix_eq :
    matrixSyndrome fourQubitCheckMatrix = fourQubitCode.syndrome := by
  ext c j; rw [matrixSyndrome_apply, fourQubitCode.syndrome_def]; fin_cases j
  · change pauliInner (fourQubitCheckMatrix 0) c = pauliInner (fourQubitCode.effGen 0) c
    rw [fourQubitCode_effGen_zero,
      show fourQubitCheckMatrix 0 = fun _ ↦ .X from funext fun i ↦ by fin_cases i <;> rfl]
  · change pauliInner (fourQubitCheckMatrix 1) c = pauliInner (fourQubitCode.effGen 1) c
    rw [fourQubitCode_effGen_one,
      show fourQubitCheckMatrix 1 = fun _ ↦ .Z from funext fun i ↦ by fin_cases i <;> rfl]

/-- Zero-syndrome words of `fourQubitCheckMatrix` are precisely `fourQubitCode.N_group`. -/
theorem setOf_matrixSyndrome_fourQubitCheckMatrix_eq_N_group :
    {c | matrixSyndrome fourQubitCheckMatrix c = 0} =
      (fourQubitCode.N_group : Set (Fin 4 → Pauli1)) := by
  ext c
  rw [Set.mem_ofPred_eq, SetLike.mem_coe, ← fourQubitCode.syndrome_eq_zero_iff_mem_N_group,
    matrixSyndrome_fourQubitCheckMatrix_eq]

private def pauliForFourQubitSyndrome (s : Fin 2 → ZMod 2) : Pauli1 :=
  if s 0 = 0 then (if s 1 = 0 then .I else .X) else (if s 1 = 0 then .Z else .Y)

private lemma pauli1Inner_pauliForFourQubitSyndrome (s : Fin 2 → ZMod 2) (j : Fin 2) :
    pauli1Inner (pauliForFourQubitSyndrome s) (fourQubitCheckMatrix j 0) = s j := by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
    fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hz2 (s 0) with h0 | h0 <;> rcases hz2 (s 1) with h1 | h1 <;> fin_cases j <;>
    simp [pauliForFourQubitSyndrome, h0, h1, fourQubitCheckMatrix, pauli1Inner_def]

private lemma partialSyndrome_fourQubit_single {t : Fin 5} (ht : 0 < t.1) (a : Pauli1) :
    partialSyndrome fourQubitCheckMatrix t (prefixWord t ![a, .I, .I, .I]) =
      fun j ↦ pauli1Inner a (fourQubitCheckMatrix j 0) := by
  ext j; rw [partialSyndrome_apply]
  have hmem : (⟨0, ht⟩ : {i : Fin 4 // i.1 < t.1}) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨0, ht⟩ (fun ⟨i, _⟩ _ hne ↦ by
    have hi0 : i ≠ 0 := fun h ↦ hne (Subtype.ext h)
    rw [prefixWord_apply]; fin_cases i
    · exact absurd rfl hi0
    all_goals exact pauli1Inner_one_left _) (fun h ↦ absurd hmem h), prefixWord_apply]
  rfl

private lemma matrixSyndrome_fourQubit_pair {k : Fin 4} (hk : k ≠ 0) (a : Pauli1) :
    matrixSyndrome fourQubitCheckMatrix
      (fun i : Fin 4 ↦ if i = 0 ∨ i = k then a else .I) = 0 := by
  ext j; rw [matrixSyndrome_apply, pauliInner_apply]
  have hcol : ∀ i : Fin 4, fourQubitCheckMatrix j i = fourQubitCheckMatrix j 0 := fun i ↦ by
    fin_cases j <;> fin_cases i <;> rfl
  have hk' : k ∈ (Finset.univ : Finset (Fin 4)).erase 0 :=
    Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 4)),
    ← Finset.add_sum_erase _ _ hk']
  have hrest : (∑ x ∈ (Finset.univ.erase 0).erase k,
      pauli1Inner (fourQubitCheckMatrix j x) (if x = 0 ∨ x = k then a else .I)) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hx1 : x ≠ k := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp only [hx0, hx1, or_self, ↓reduceIte]; exact pauli1Inner_one_right _
  rw [hrest, add_zero, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h), hcol k]
  exact CharTwo.add_self_eq_zero _

private lemma card_V_complete_pos {t : Fin 5} (ht : 0 < t.1) :
    Fintype.card ((bcjrCompleteTrellis fourQubitCheckMatrix).V t) = 4 := by
  let e : (bcjrCompleteTrellis fourQubitCheckMatrix).V t ≃ (Fin 2 → ZMod 2) :=
    ⟨Subtype.val, fun s ↦ ⟨s, prefixWord t ![pauliForFourQubitSyndrome s, .I, .I, .I], by
        rw [partialSyndrome_fourQubit_single ht]; ext j
        exact pauli1Inner_pauliForFourQubitSyndrome s j⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]; decide

/-- Layer vertex cardinalities of `bcjrCompleteTrellis fourQubitCheckMatrix` are `1, 4, 4, 4, 4`
(matching `fig:BCJR`). -/
theorem bcjrCompleteTrellis_fourQubit_card_V (t : Fin 5) :
    Fintype.card ((bcjrCompleteTrellis fourQubitCheckMatrix).V t) = if t = 0 then 1 else 4 := by
  fin_cases t
  · exact bcjrCompleteTrellis_isRooted fourQubitCheckMatrix
  all_goals exact card_V_complete_pos (by decide)

/-- The complete BCJR-Wolf trellis of the `[[4, 2, 2]]` code has `17` vertices. -/
theorem bcjrCompleteTrellis_fourQubit_numVertices :
    (bcjrCompleteTrellis fourQubitCheckMatrix).numVertices = 17 := by
  change ∑ t : Fin 5, Fintype.card ((bcjrCompleteTrellis fourQubitCheckMatrix).V t) = 17
  simp_rw [bcjrCompleteTrellis_fourQubit_card_V]; decide

private lemma card_E_complete_of_pos {t : Fin 4} :
    ((bcjrCompleteTrellis fourQubitCheckMatrix).E t).card =
      Fintype.card ((bcjrCompleteTrellis fourQubitCheckMatrix).V t.castSucc) * 4 := by
  have hsucc : ∀ s : Fin 2 → ZMod 2,
      ∃ p : PrefixWord (fun _ ↦ Pauli1) t.succ, partialSyndrome fourQubitCheckMatrix t.succ p = s :=
    fun s ↦ ⟨prefixWord t.succ ![pauliForFourQubitSyndrome s, .I, .I, .I], by
      rw [partialSyndrome_fourQubit_single (Nat.succ_pos t.1)]
      ext j; exact pauli1Inner_pauliForFourQubitSyndrome s j⟩
  let e : ((bcjrCompleteTrellis fourQubitCheckMatrix).V t.castSucc × Pauli1) ≃
      ((bcjrCompleteTrellis fourQubitCheckMatrix).E t) :=
    ⟨fun ⟨u, a⟩ ↦ ⟨(u, ⟨u.1 + fun j ↦ pauli1Inner a (fourQubitCheckMatrix j t), hsucc _⟩, a),
        (mem_bcjrCompleteTrellis_E fourQubitCheckMatrix).mpr rfl⟩,
      fun ⟨edge, _⟩ ↦ (edge.1, edge.2.2), fun ⟨_, _⟩ ↦ rfl,
      fun ⟨⟨_, _, _⟩, he⟩ ↦ Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.ext
        ((mem_bcjrCompleteTrellis_E fourQubitCheckMatrix).mp he).symm) rfl))⟩
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_prod, fintype_card_pauli1]

/-- Section edge cardinalities of `bcjrCompleteTrellis fourQubitCheckMatrix` are `4, 16, 16, 16`. -/
theorem bcjrCompleteTrellis_fourQubit_card_E (t : Fin 4) :
    ((bcjrCompleteTrellis fourQubitCheckMatrix).E t).card = if t = 0 then 4 else 16 := by
  rw [card_E_complete_of_pos]; fin_cases t <;> simp [bcjrCompleteTrellis_fourQubit_card_V]

/-- The complete BCJR-Wolf trellis of the `[[4, 2, 2]]` code has `52` edges. -/
theorem bcjrCompleteTrellis_fourQubit_numEdges :
    (bcjrCompleteTrellis fourQubitCheckMatrix).numEdges = 52 := by
  change ∑ t : Fin 4, ((bcjrCompleteTrellis fourQubitCheckMatrix).E t).card = 52
  simp_rw [bcjrCompleteTrellis_fourQubit_card_E]; decide

private lemma fourQubit_zero_mem_V_interior {t : Fin 5} (ht0 : 0 < t.1) (ht4 : t.1 < 4)
    (s : Fin 2 → ZMod 2) :
    ∃ v : (bcjrSyndromeTrellis fourQubitCheckMatrix 0).V t, v.1.1 = s := by
  let k : Fin 4 := ⟨t.1, ht4⟩
  let w : Fin 4 → Pauli1 := fun i ↦ if i = 0 ∨ i = k then pauliForFourQubitSyndrome s else .I
  have hw0 : matrixSyndrome fourQubitCheckMatrix w = 0 :=
    matrixSyndrome_fourQubit_pair (Fin.ne_of_val_ne ht0.ne') _
  let q := bcjrCompletePathOfWord fourQubitCheckMatrix w
  have hqs : (q.verts t).1 = s := by
    rw [bcjrCompletePathOfWord_verts]; ext j; rw [partialSyndrome_apply]
    have hmem : (⟨0, ht0⟩ : {i : Fin 4 // i.1 < t.1}) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, ht0⟩ (fun ⟨i, hi⟩ _ hne ↦ by
      have hi0 : i ≠ 0 := fun h ↦ hne (Subtype.ext h)
      have hik : i ≠ k := fun h ↦ absurd (congrArg Fin.val h) hi.ne
      rw [prefixWord_apply]
      change pauli1Inner (if i = 0 ∨ i = k then pauliForFourQubitSyndrome s else .I) _ = 0
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr ⟨hi0, hik⟩))]
      exact pauli1Inner_one_left _) (fun h ↦ absurd hmem h), prefixWord_apply]
    change pauli1Inner (if (0 : Fin 4) = 0 ∨ (0 : Fin 4) = k then _ else .I) _ = _
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h)]
    exact pauli1Inner_pauliForFourQubitSyndrome s j
  refine ⟨⟨q.verts t, q, rfl, ?_⟩, hqs⟩
  rw [bcjrCompleteTrellis_path_last, bcjrCompletePathOfWord_word, hw0]

private lemma card_V_syndrome_interior {t : Fin 5} (ht0 : 0 < t.1) (ht4 : t.1 < 4) :
    Fintype.card ((bcjrSyndromeTrellis fourQubitCheckMatrix 0).V t) = 4 := by
  classical
  let e : (bcjrSyndromeTrellis fourQubitCheckMatrix 0).V t ≃ (Fin 2 → ZMod 2) :=
    ⟨fun v ↦ v.1.1, fun s ↦ (fourQubit_zero_mem_V_interior ht0 ht4 s).choose,
      fun _ ↦ Subtype.ext (Subtype.ext (fourQubit_zero_mem_V_interior ht0 ht4 _).choose_spec),
      fun s ↦ (fourQubit_zero_mem_V_interior ht0 ht4 s).choose_spec⟩
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]; decide

/-- Layer vertex cardinalities of `bcjrSyndromeTrellis fourQubitCheckMatrix 0` are
`1, 4, 4, 4, 1` (matching `fig:fourqubit` / `trellis1.tex`). -/
theorem bcjrSyndromeTrellis_fourQubit_card_V (t : Fin 5) :
    Fintype.card ((bcjrSyndromeTrellis fourQubitCheckMatrix 0).V t) =
      if t = 0 ∨ t = Fin.last 4 then 1 else 4 := by
  have hS := (bcjrSyndromeTrellis_presentsCode fourQubitCheckMatrix
    ⟨1, matrixSyndrome_one fourQubitCheckMatrix⟩).1
  fin_cases t
  · simpa using hS.1
  · exact card_V_syndrome_interior (by decide) (by decide)
  · exact card_V_syndrome_interior (by decide) (by decide)
  · exact card_V_syndrome_interior (by decide) (by decide)
  · simpa using hS.2

/-- The minimal zero-syndrome BCJR-Wolf trellis of the `[[4, 2, 2]]` code has `14` vertices. -/
theorem bcjrSyndromeTrellis_fourQubit_numVertices :
    (bcjrSyndromeTrellis fourQubitCheckMatrix 0).numVertices = 14 := by
  change ∑ t : Fin 5, Fintype.card ((bcjrSyndromeTrellis fourQubitCheckMatrix 0).V t) = 14
  simp_rw [bcjrSyndromeTrellis_fourQubit_card_V]; decide

private lemma card_E_syndrome_into_interior {t : Fin 4} (ht3 : t.1 < 3) :
    ((bcjrSyndromeTrellis fourQubitCheckMatrix 0).E t).card =
      Fintype.card ((bcjrSyndromeTrellis fourQubitCheckMatrix 0).V t.castSucc) * 4 := by
  classical
  have hsucc : ∀ s : Fin 2 → ZMod 2,
      ∃ v : (bcjrSyndromeTrellis fourQubitCheckMatrix 0).V t.succ, v.1.1 = s :=
    fourQubit_zero_mem_V_interior (Nat.succ_pos t.1) (by simp; omega)
  let e : ((bcjrSyndromeTrellis fourQubitCheckMatrix 0).V t.castSucc × Pauli1) ≃
      ((bcjrSyndromeTrellis fourQubitCheckMatrix 0).E t) :=
    ⟨fun ⟨u, a⟩ ↦
        let s := u.1.1 + fun j ↦ pauli1Inner a (fourQubitCheckMatrix j t)
        ⟨(u, (hsucc s).choose, a), (mem_bcjrSyndromeTrellis_E fourQubitCheckMatrix 0).mpr
          ((mem_bcjrCompleteTrellis_E fourQubitCheckMatrix).mpr ((hsucc s).choose_spec))⟩,
      fun ⟨edge, _⟩ ↦ (edge.1, edge.2.2), fun ⟨_, _⟩ ↦ rfl,
      fun ⟨⟨_, _, _⟩, he⟩ ↦ Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.ext (Subtype.ext
        (((hsucc _).choose_spec).trans ((mem_bcjrCompleteTrellis_E fourQubitCheckMatrix).mp
          ((mem_bcjrSyndromeTrellis_E fourQubitCheckMatrix 0).mp he)).symm))) rfl))⟩
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_prod, fintype_card_pauli1]

private noncomputable def fourQubitLastVert :
    (bcjrSyndromeTrellis fourQubitCheckMatrix 0).V (3 : Fin 4).succ :=
  ⟨(bcjrCompletePathOfWord fourQubitCheckMatrix 1).verts (3 : Fin 4).succ,
    bcjrCompletePathOfWord fourQubitCheckMatrix 1, rfl, by
    rw [bcjrCompleteTrellis_path_last, bcjrCompletePathOfWord_word, matrixSyndrome_one]⟩

private lemma fourQubitLastVert_val : fourQubitLastVert.1.1 = 0 := by
  have hfin : (3 : Fin 4).succ = Fin.last 4 := rfl
  change ((bcjrCompletePathOfWord fourQubitCheckMatrix 1).verts (3 : Fin 4).succ).1 = 0
  rw [hfin, bcjrCompletePathOfWord_verts, partialSyndrome_last, matrixSyndrome_one]

private lemma card_E_syndrome_last :
    ((bcjrSyndromeTrellis fourQubitCheckMatrix 0).E 3).card = 4 := by
  classical
  have hprev : ∀ s : Fin 2 → ZMod 2,
      ∃ u : (bcjrSyndromeTrellis fourQubitCheckMatrix 0).V (3 : Fin 4).castSucc, u.1.1 = s :=
    fourQubit_zero_mem_V_interior (by decide) (by decide)
  have hv_unique : ∀ v : (bcjrSyndromeTrellis fourQubitCheckMatrix 0).V (3 : Fin 4).succ,
      v = fourQubitLastVert := fun v ↦ by
    obtain ⟨q₁, hq₁, hσ₁⟩ := v.2
    have hfin : (3 : Fin 4).succ = Fin.last 4 := rfl
    have hv1 : v.1.1 = 0 := by
      rw [← congrArg Subtype.val hq₁]; exact (congrArg (fun t ↦ (q₁.verts t).1) hfin).trans hσ₁
    exact Subtype.ext (Subtype.ext (hv1.trans fourQubitLastVert_val.symm))
  have hcard : (Finset.univ : Finset Pauli1).card =
      ((bcjrSyndromeTrellis fourQubitCheckMatrix 0).E 3).card := by
    refine Finset.card_bij
      (fun a _ ↦ ((hprev fun j ↦ pauli1Inner a (fourQubitCheckMatrix j 3)).choose,
        fourQubitLastVert, a))
      (fun a _ ↦ (mem_bcjrSyndromeTrellis_E fourQubitCheckMatrix 0).mpr
        ((mem_bcjrCompleteTrellis_E fourQubitCheckMatrix).mpr (by
          ext j; rw [fourQubitLastVert_val, Pi.add_apply,
            (hprev fun j ↦ pauli1Inner a (fourQubitCheckMatrix j 3)).choose_spec]
          exact (CharTwo.add_self_eq_zero _).symm)))
      (fun _ _ _ _ h ↦ congrArg (fun x ↦ x.2.2) h)
      (fun ⟨u, v, a⟩ he ↦ ⟨a, Finset.mem_univ a, ?_⟩)
    have hvc := (mem_bcjrCompleteTrellis_E fourQubitCheckMatrix).mp
      ((mem_bcjrSyndromeTrellis_E fourQubitCheckMatrix 0).mp he)
    have hv0 : v = fourQubitLastVert := hv_unique v
    have hveq : v.1.1 = 0 := (congrArg (fun x ↦ x.1.1) hv0).trans fourQubitLastVert_val
    let s : Fin 2 → ZMod 2 := fun j ↦ pauli1Inner a (fourQubitCheckMatrix j 3)
    have hu : u.1.1 = s := by
      ext j; have hcj := congrFun hvc j; rw [hveq, Pi.zero_apply, Pi.add_apply] at hcj
      exact zmod2_add_eq_zero_iff.mp hcj.symm
    exact Prod.ext (Subtype.ext (Subtype.ext (((hprev s).choose_spec).trans hu.symm)))
      (Prod.ext hv0.symm rfl)
  rw [← hcard, Finset.card_univ, fintype_card_pauli1]

/-- Section edge cardinalities of `bcjrSyndromeTrellis fourQubitCheckMatrix 0` are
`4, 16, 16, 4` (matching `fig:fourqubit` / `trellis1.tex`). -/
theorem bcjrSyndromeTrellis_fourQubit_card_E (t : Fin 4) :
    ((bcjrSyndromeTrellis fourQubitCheckMatrix 0).E t).card =
      if t = 0 ∨ t = 3 then 4 else 16 := by
  fin_cases t
  · rw [card_E_syndrome_into_interior (by decide), bcjrSyndromeTrellis_fourQubit_card_V]; decide
  · rw [card_E_syndrome_into_interior (by decide), bcjrSyndromeTrellis_fourQubit_card_V]; decide
  · rw [card_E_syndrome_into_interior (by decide), bcjrSyndromeTrellis_fourQubit_card_V]; decide
  · exact card_E_syndrome_last

/-- The minimal zero-syndrome BCJR-Wolf trellis of the `[[4, 2, 2]]` code has `40` edges. -/
theorem bcjrSyndromeTrellis_fourQubit_numEdges :
    (bcjrSyndromeTrellis fourQubitCheckMatrix 0).numEdges = 40 := by
  change ∑ t : Fin 4, ((bcjrSyndromeTrellis fourQubitCheckMatrix 0).E t).card = 40
  simp_rw [bcjrSyndromeTrellis_fourQubit_card_E]; decide

/-- `bcjrSyndromeTrellis fourQubitCheckMatrix 0` is the minimal reduced biproper trellis
presenting `fourQubitCode.N_group`. -/
theorem bcjrSyndromeTrellis_fourQubit_isMinimal :
    (bcjrSyndromeTrellis fourQubitCheckMatrix 0).IsReduced ∧
      (bcjrSyndromeTrellis fourQubitCheckMatrix 0).IsBiproper ∧
      (bcjrSyndromeTrellis fourQubitCheckMatrix 0).PresentsCode
        (fourQubitCode.N_group : Set (Fin 4 → Pauli1)) ∧
      (bcjrSyndromeTrellis fourQubitCheckMatrix 0).IsMinimal
        (fourQubitCode.N_group : Set (Fin 4 → Pauli1)) := by
  have hm := bcjrSyndromeTrellis_stabilizer_isMinimal.{0}
    fourQubitCode fourQubitCheckMatrix setOf_matrixSyndrome_fourQubitCheckMatrix_eq_N_group
  exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1⟩

end FourQubitExample

end Papers.arxiv_2410_07897
