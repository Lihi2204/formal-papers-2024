module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyi Liu, Weijie Du, Lin Lin, James P.
   Vary, Chao Yang, "An Efficient Quantum Circuit for Block Encoding a Pairing Hamiltonian",
   arXiv:2402.11205 (v3), https://arxiv.org/abs/2402.11205. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11205.CliffordTDecomposition

/-!
# Syntactic Clifford+$T$ + $CR_y$ Complete-Circuit Realization (`arXiv:2402.11205v3`)

This module compiles the complete pairing-Hamiltonian block-encoding circuits
`uhCompleteCircuitTwoCNOT` and its literal Figure 6 Slice-4 variant
`uhCompleteCircuitTwoCNOTLiteral` into explicit syntactic gate lists over
$\{H, X, T, T^\dagger, \mathrm{CNOT}, CR_y\}$ (`CliffordTDecomposition.lean`) using `m + 1`
clean scratch ancillas, and proves that their syntactic gate counts match the formulas of
Section 4.4 (`circuit.tex:592`) and the repaired Slice-4 bounds under standard Lean axioms:

1. **Wire allocation and clean-ancilla semantics (`uhTotalWires`, `joinUHScratch`,
   `CleanRealizes`)**: composes block-level gate lists while returning all `m + 1` scratch
   ancillas to `false`.
2. **Component gate lists (`uhDiffusionGates`, `uhOHGates`, `uBlockTwoCNOTGates`,
   `uBlockTwoCNOTLiteralGates`)**: exact `CleanRealizes` proofs for diffusion, controlled-$R_y$
   rotation oracle $O_{\mathcal{H}}$, and diagonal/off-diagonal $U_\ell$ blocks.
3. **Complete circuit compilation (`completeCircuitTwoCNOTGates`,
   `completeCircuitTwoCNOTLiteralGates`)**: syntactic two-qubit, CNOT, controlled-$R_y$, and
   $T$-gate count equalities for off-diagonal terms and upper bounds for arbitrary term tuples.
-/

public section

open scoped Matrix Kronecker Matrix.Norms.L2Operator
open QuantumInformation

namespace Papers.arxiv_2402_11205

/-! ### 1. Wire allocation and clean-ancilla circuit realization -/

/-- Total physical qubit count `(3 + m + n) + (m + 1)` for syntactic gate-list realization of
`UHReg m n` with `m + 1` clean scratch ancillas. -/
def uhTotalWires (m n : ℕ) : ℕ := 3 + m + n + (m + 1)

/-- Validation qubit wire `v` (`0`). -/
def uhVWire (m n : ℕ) : Fin (uhTotalWires m n) := ⟨0, by unfold uhTotalWires; omega⟩

/-- Controlling ancilla wire `a` (`1`). -/
def uhAWire (m n : ℕ) : Fin (uhTotalWires m n) := ⟨1, by unfold uhTotalWires; omega⟩

/-- Rotation ancilla wire `r` (`2`). -/
def uhRWire (m n : ℕ) : Fin (uhTotalWires m n) := ⟨2, by unfold uhTotalWires; omega⟩

/-- Selection register wire `ℓ i` (`3 + i`). -/
def uhSelWire (m n : ℕ) (i : Fin m) : Fin (uhTotalWires m n) :=
  ⟨3 + i.1, by unfold uhTotalWires; omega⟩

/-- Fock register wire `j i` (`3 + m + i`). -/
def uhJWire (m n : ℕ) (i : Fin n) : Fin (uhTotalWires m n) :=
  ⟨3 + m + i.1, by unfold uhTotalWires; omega⟩

/-- Clean scratch ancilla wire `s i` (`3 + m + n + i`). -/
def uhScratchWire (m n : ℕ) (i : Fin (m + 1)) : Fin (uhTotalWires m n) :=
  ⟨3 + m + n + i.1, by unfold uhTotalWires; omega⟩

private lemma uhWire_disjoint (m n : ℕ) :
    uhVWire m n ≠ uhAWire m n ∧
      uhVWire m n ≠ uhRWire m n ∧
      uhAWire m n ≠ uhRWire m n ∧
      (∀ i : Fin m, uhVWire m n ≠ uhSelWire m n i) ∧
      (∀ i : Fin m, uhAWire m n ≠ uhSelWire m n i) ∧
      (∀ i : Fin m, uhRWire m n ≠ uhSelWire m n i) ∧
      (∀ i : Fin n, uhVWire m n ≠ uhJWire m n i) ∧
      (∀ i : Fin n, uhAWire m n ≠ uhJWire m n i) ∧
      (∀ i : Fin n, uhRWire m n ≠ uhJWire m n i) ∧
      (∀ i : Fin (m + 1), uhVWire m n ≠ uhScratchWire m n i) ∧
      (∀ i : Fin (m + 1), uhAWire m n ≠ uhScratchWire m n i) ∧
      (∀ i : Fin (m + 1), uhRWire m n ≠ uhScratchWire m n i) ∧
      (∀ (i : Fin m) (k : Fin n), uhSelWire m n i ≠ uhJWire m n k) ∧
      (∀ (i : Fin m) (k : Fin (m + 1)), uhSelWire m n i ≠ uhScratchWire m n k) ∧
      (∀ (i : Fin n) (k : Fin (m + 1)), uhJWire m n i ≠ uhScratchWire m n k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;>
    simp only [uhVWire, uhAWire, uhRWire, uhSelWire, uhJWire, uhScratchWire, ne_eq, Fin.ext_iff] <;>
    omega

private lemma uhSelWire_injective (m n : ℕ) : Function.Injective (uhSelWire m n) := by
  intro i₁ i₂ h; exact Fin.ext (by simp only [uhSelWire, Fin.ext_iff] at h; omega)

private lemma uhJWire_injective (m n : ℕ) : Function.Injective (uhJWire m n) := by
  intro i₁ i₂ h; exact Fin.ext (by simp only [uhJWire, Fin.ext_iff] at h; omega)

private lemma uhScratchWire_injective (m n : ℕ) : Function.Injective (uhScratchWire m n) := by
  intro i₁ i₂ h; exact Fin.ext (by simp only [uhScratchWire, Fin.ext_iff] at h; omega)

/-- Embedding of `(UHReg m n) × (Fin (m + 1) → Bool)` into `Fin (uhTotalWires m n) → Bool`. -/
def joinUHScratch (m n : ℕ) (u : UHReg m n) (s : Fin (m + 1) → Bool) :
    Fin (uhTotalWires m n) → Bool :=
  fun k ↦
    if _ : k.1 = 0 then u.1
    else if _ : k.1 = 1 then u.2.1
    else if _ : k.1 = 2 then u.2.2.1
    else if hℓ : k.1 < 3 + m then u.2.2.2.1 ⟨k.1 - 3, by omega⟩
    else if hj : k.1 < 3 + m + n then u.2.2.2.2 ⟨k.1 - (3 + m), by omega⟩
    else s ⟨k.1 - (3 + m + n), by have hk := k.2; unfold uhTotalWires at hk; omega⟩

@[simp]
private lemma joinUHScratch_v (m n : ℕ) (v a r : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool)
    (s : Fin (m + 1) → Bool) :
    joinUHScratch m n (v, a, r, ℓ, j) s (uhVWire m n) = v := rfl

@[simp]
private lemma joinUHScratch_a (m n : ℕ) (v a r : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool)
    (s : Fin (m + 1) → Bool) :
    joinUHScratch m n (v, a, r, ℓ, j) s (uhAWire m n) = a := rfl

@[simp]
private lemma joinUHScratch_r (m n : ℕ) (v a r : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool)
    (s : Fin (m + 1) → Bool) :
    joinUHScratch m n (v, a, r, ℓ, j) s (uhRWire m n) = r := rfl

@[simp]
private lemma joinUHScratch_sel (m n : ℕ) (v a r : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool)
    (s : Fin (m + 1) → Bool) (i : Fin m) :
    joinUHScratch m n (v, a, r, ℓ, j) s (uhSelWire m n i) = ℓ i := by
  have hi := i.2; dsimp [joinUHScratch, uhSelWire]
  split_ifs <;> first | (exfalso; omega) | (congr 1; exact Fin.ext (by dsimp; omega))

@[simp]
private lemma joinUHScratch_j (m n : ℕ) (v a r : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool)
    (s : Fin (m + 1) → Bool) (i : Fin n) :
    joinUHScratch m n (v, a, r, ℓ, j) s (uhJWire m n i) = j i := by
  have hi := i.2; dsimp [joinUHScratch, uhJWire]
  split_ifs <;> first | (exfalso; omega) | (congr 1; exact Fin.ext (by dsimp; omega))

@[simp]
private lemma joinUHScratch_scratch (m n : ℕ) (v a r : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool)
    (s : Fin (m + 1) → Bool) (i : Fin (m + 1)) :
    joinUHScratch m n (v, a, r, ℓ, j) s (uhScratchWire m n i) = s i := by
  have hi := i.2; dsimp [joinUHScratch, uhScratchWire]
  split_ifs <;> first | (exfalso; omega) | (congr 1; exact Fin.ext (by dsimp; omega))

private lemma update_joinUHScratch_v (m n : ℕ) (v a r : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool)
    (s : Fin (m + 1) → Bool) (v' : Bool) :
    Function.update (joinUHScratch m n (v, a, r, ℓ, j) s) (uhVWire m n) v' =
      joinUHScratch m n (v', a, r, ℓ, j) s := by
  ext k
  rcases eq_or_ne k (uhVWire m n) with rfl | hne
  · simp
  · rw [Function.update_of_ne hne]
    have hk0 : k.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
    dsimp [joinUHScratch]; split_ifs <;> first | rfl | omega

private lemma update_joinUHScratch_a (m n : ℕ) (v a r : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool)
    (s : Fin (m + 1) → Bool) (a' : Bool) :
    Function.update (joinUHScratch m n (v, a, r, ℓ, j) s) (uhAWire m n) a' =
      joinUHScratch m n (v, a', r, ℓ, j) s := by
  ext k
  rcases eq_or_ne k (uhAWire m n) with rfl | hne
  · simp
  · rw [Function.update_of_ne hne]
    have hk1 : k.1 ≠ 1 := fun h ↦ hne (Fin.ext h)
    dsimp only [joinUHScratch]
    split_ifs <;> rfl

private lemma update_joinUHScratch_r (m n : ℕ) (v a r : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool)
    (s : Fin (m + 1) → Bool) (r' : Bool) :
    Function.update (joinUHScratch m n (v, a, r, ℓ, j) s) (uhRWire m n) r' =
      joinUHScratch m n (v, a, r', ℓ, j) s := by
  ext k
  rcases eq_or_ne k (uhRWire m n) with rfl | hne
  · simp
  · rw [Function.update_of_ne hne]
    have hk2 : k.1 ≠ 2 := fun h ↦ hne (Fin.ext h)
    dsimp only [joinUHScratch]
    split_ifs <;> rfl

private lemma update_joinUHScratch_sel (m n : ℕ) (v a r : Bool) (ℓ : Fin m → Bool)
    (j : Fin n → Bool) (s : Fin (m + 1) → Bool) (i : Fin m) (b : Bool) :
    Function.update (joinUHScratch m n (v, a, r, ℓ, j) s) (uhSelWire m n i) b =
      joinUHScratch m n (v, a, r, Function.update ℓ i b, j) s := by
  ext k
  rcases eq_or_ne k (uhSelWire m n i) with rfl | hne
  · simp
  · rw [Function.update_of_ne hne]
    dsimp only [joinUHScratch]
    split_ifs with h0 h1 h2 hℓ
    · rfl
    · rfl
    · rfl
    · rw [Function.update_of_ne]
      intro heq
      have heq' : k.1 - 3 = i.1 := congrArg Fin.val heq
      apply hne; exact Fin.ext (by simp only [uhSelWire]; omega)
    · rfl
    · rfl

private lemma update_joinUHScratch_j (m n : ℕ) (v a r : Bool) (ℓ : Fin m → Bool)
    (j : Fin n → Bool) (s : Fin (m + 1) → Bool) (i : Fin n) (b : Bool) :
    Function.update (joinUHScratch m n (v, a, r, ℓ, j) s) (uhJWire m n i) b =
      joinUHScratch m n (v, a, r, ℓ, Function.update j i b) s := by
  ext k
  rcases eq_or_ne k (uhJWire m n i) with rfl | hne
  · simp
  · rw [Function.update_of_ne hne]
    dsimp only [joinUHScratch]
    split_ifs with h0 h1 h2 hℓ hj
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [Function.update_of_ne]
      intro heq
      have heq' : k.1 - (3 + m) = i.1 := congrArg Fin.val heq
      apply hne; exact Fin.ext (by simp only [uhJWire]; omega)
    · rfl

/-- Selection-control list matching `ℓ = ℓ₀` on `Fin (uhTotalWires m n)`. -/
def selCtrls (m n : ℕ) (ℓ₀ : Fin m → Bool) : List (Fin (uhTotalWires m n) × Bool) :=
  List.ofFn fun i : Fin m ↦ (uhSelWire m n i, ℓ₀ i)

/-- Clean scratch wire list `[uhScratchWire m n 0, ..., uhScratchWire m n m]`. -/
def scratchList (m n : ℕ) : List (Fin (uhTotalWires m n)) :=
  List.ofFn (uhScratchWire m n)

@[simp]
private lemma selCtrls_length (m n : ℕ) (ℓ₀ : Fin m → Bool) :
    (selCtrls m n ℓ₀).length = m := by simp [selCtrls]

@[simp]
private lemma scratchList_length (m n : ℕ) :
    (scratchList m n).length = m + 1 := by simp [scratchList]

private lemma selCtrls_map_fst (m n : ℕ) (ℓ₀ : Fin m → Bool) :
    (selCtrls m n ℓ₀).map Prod.fst = List.ofFn (uhSelWire m n) := by
  simp [selCtrls, Function.comp_def]

private lemma selCtrls_nodup (m n : ℕ) (ℓ₀ : Fin m → Bool) :
    ((selCtrls m n ℓ₀).map Prod.fst).Nodup := by
  rw [selCtrls_map_fst]
  exact (List.nodup_ofFn).mpr (uhSelWire_injective m n)

private lemma scratchList_nodup (m n : ℕ) : (scratchList m n).Nodup := by
  rw [scratchList]
  exact (List.nodup_ofFn).mpr (uhScratchWire_injective m n)

private lemma mem_selCtrls_iff (m n : ℕ) (ℓ₀ : Fin m → Bool)
    (p : Fin (uhTotalWires m n) × Bool) :
    p ∈ selCtrls m n ℓ₀ ↔ ∃ i : Fin m, (uhSelWire m n i, ℓ₀ i) = p := by
  rw [selCtrls, List.mem_ofFn]

private lemma mem_selCtrls_fst_iff (m n : ℕ) (ℓ₀ : Fin m → Bool) (w : Fin (uhTotalWires m n)) :
    w ∈ (selCtrls m n ℓ₀).map Prod.fst ↔ ∃ i : Fin m, uhSelWire m n i = w := by
  rw [selCtrls_map_fst, List.mem_ofFn]

private lemma mem_scratchList_iff (m n : ℕ) (w : Fin (uhTotalWires m n)) :
    w ∈ scratchList m n ↔ ∃ i : Fin (m + 1), uhScratchWire m n i = w := by
  rw [scratchList, List.mem_ofFn]

private lemma selCtrls_eval_iff (m n : ℕ) (ℓ₀ : Fin m → Bool) (v a r : Bool)
    (ℓ : Fin m → Bool) (j : Fin n → Bool) (s : Fin (m + 1) → Bool) :
    (∀ p ∈ selCtrls m n ℓ₀, joinUHScratch m n (v, a, r, ℓ, j) s p.1 = p.2) ↔ ℓ = ℓ₀ := by
  simp only [mem_selCtrls_iff]
  constructor
  · intro h; ext i; simpa using h (uhSelWire m n i, ℓ₀ i) ⟨i, rfl⟩
  · rintro rfl _ ⟨i, rfl⟩; simp

private lemma uhWire_not_mem_selCtrls (m n : ℕ) (ℓ₀ : Fin m → Bool) :
    uhVWire m n ∉ (selCtrls m n ℓ₀).map Prod.fst ∧
      uhAWire m n ∉ (selCtrls m n ℓ₀).map Prod.fst ∧
      uhRWire m n ∉ (selCtrls m n ℓ₀).map Prod.fst ∧
      (∀ k : Fin n, uhJWire m n k ∉ (selCtrls m n ℓ₀).map Prod.fst) ∧
      List.Disjoint ((selCtrls m n ℓ₀).map Prod.fst) (scratchList m n) := by
  have hd := uhWire_disjoint m n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_selCtrls_fst_iff]; rintro ⟨i, hi⟩; exact hd.2.2.2.1 i hi.symm
  · rw [mem_selCtrls_fst_iff]; rintro ⟨i, hi⟩; exact hd.2.2.2.2.1 i hi.symm
  · rw [mem_selCtrls_fst_iff]; rintro ⟨i, hi⟩; exact hd.2.2.2.2.2.1 i hi.symm
  · intro k; rw [mem_selCtrls_fst_iff]; rintro ⟨i, hi⟩; exact hd.2.2.2.2.2.2.2.2.2.2.2.2.1 i k hi
  · intro w hw1 hw2
    rw [mem_selCtrls_fst_iff] at hw1
    rw [mem_scratchList_iff] at hw2
    rcases hw1 with ⟨i, rfl⟩
    rcases hw2 with ⟨k, hk⟩
    exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i k hk.symm

private lemma uhWire_not_mem_scratchList (m n : ℕ) :
    uhVWire m n ∉ scratchList m n ∧
      uhAWire m n ∉ scratchList m n ∧
      uhRWire m n ∉ scratchList m n ∧
      (∀ k : Fin n, uhJWire m n k ∉ scratchList m n) := by
  have hd := uhWire_disjoint m n
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_scratchList_iff]; rintro ⟨k, hk⟩; exact hd.2.2.2.2.2.2.2.2.2.1 k hk.symm
  · rw [mem_scratchList_iff]; rintro ⟨k, hk⟩; exact hd.2.2.2.2.2.2.2.2.2.2.1 k hk.symm
  · rw [mem_scratchList_iff]; rintro ⟨k, hk⟩; exact hd.2.2.2.2.2.2.2.2.2.2.2.1 k hk.symm
  · intro i; rw [mem_scratchList_iff]; rintro ⟨k, hk⟩
    exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i k hk.symm

/-- Clean-ancilla realization predicate: starting with all `m + 1` scratch ancillas in `|0⟩`,
the compiled gate list `gs` acts identically to `U` on `UHReg m n` and restores all scratch
ancillas cleanly to `|0⟩`. -/
def CleanRealizes (m n : ℕ) (U : Matrix (UHReg m n) (UHReg m n) ℂ)
    (gs : List (ElemGate (uhTotalWires m n))) : Prop :=
  ∀ y : UHReg m n,
    gateListMatrix gs *ᵥ Pi.single (joinUHScratch m n y (fun _ ↦ false)) 1 =
      ∑ x : UHReg m n, U x y • Pi.single (joinUHScratch m n x (fun _ ↦ false)) 1

lemma CleanRealizes.nil (m n : ℕ) :
    CleanRealizes m n (1 : Matrix (UHReg m n) (UHReg m n) ℂ) [] := by
  intro y
  rw [gateListMatrix_nil, Matrix.one_mulVec]
  rw [Finset.sum_eq_single y]
  · rw [Matrix.one_apply_eq]; simp
  · intro x _ hx; rw [Matrix.one_apply_ne hx]; simp
  · simp

lemma CleanRealizes.mul {m n : ℕ} {U₁ U₂ : Matrix (UHReg m n) (UHReg m n) ℂ}
    {gs₁ gs₂ : List (ElemGate (uhTotalWires m n))}
    (h₁ : CleanRealizes m n U₁ gs₁) (h₂ : CleanRealizes m n U₂ gs₂) :
    CleanRealizes m n (U₂ * U₁) (gs₁ ++ gs₂) := by
  intro y
  have h₂' := fun z ↦ h₂ z
  rw [gateListMatrix_append, ← Matrix.mulVec_mulVec, h₁ y, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, h₂']
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

private lemma CleanRealizes.of_perm {m n : ℕ} {U : Matrix (UHReg m n) (UHReg m n) ℂ}
    {gs : List (ElemGate (uhTotalWires m n))} (f : UHReg m n → UHReg m n)
    (hU : ∀ y, U *ᵥ Pi.single y 1 = Pi.single (f y) 1)
    (hgs : ∀ y, gateListMatrix gs *ᵥ Pi.single (joinUHScratch m n y (fun _ ↦ false)) 1 =
      Pi.single (joinUHScratch m n (f y) (fun _ ↦ false)) 1) :
    CleanRealizes m n U gs := by
  intro y
  rw [hgs y, Finset.sum_eq_single (f y)]
  · have hcol : U (f y) y = 1 := by
      have h := congrFun (hU y) (f y)
      simpa [Matrix.mulVec_single_one, Matrix.col_apply] using h
    simp [hcol]
  · intro x _ hx
    have hcol : U x y = 0 := by
      have h := congrFun (hU y) x
      simpa [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply, hx] using h
    simp [hcol]
  · simp

private lemma CleanRealizes.reverse_prod_flatten {m n : ℕ}
    (ps : List (Matrix (UHReg m n) (UHReg m n) ℂ × List (ElemGate (uhTotalWires m n))))
    (hps : ∀ p ∈ ps, CleanRealizes m n p.1 p.2) :
    CleanRealizes m n (ps.map Prod.fst).reverse.prod (ps.map Prod.snd).flatten := by
  induction ps with
  | nil => simpa using CleanRealizes.nil m n
  | cons p tl ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, List.flatten_cons]
    exact CleanRealizes.mul (hps p (by simp))
      (ih fun q hq ↦ hps q (List.mem_cons_of_mem p hq))

/-! ### 2. Diffusion and controlled-rotation gate lists -/

/-- Syntactic Hadamard gate list realizing `uhDiffusion m n`. -/
def uhDiffusionGates (m n : ℕ) : List (ElemGate (uhTotalWires m n)) :=
  (List.finRange m).map fun i ↦ .h (uhSelWire m n i)

lemma uhDiffusionGates_counts (m n : ℕ) :
    twoQubitCount (uhDiffusionGates m n) = 0 ∧
      cnotCount (uhDiffusionGates m n) = 0 ∧
      mcryCount (uhDiffusionGates m n) = 0 ∧
      tGateCount (uhDiffusionGates m n) = 0 := by
  have haux : ∀ ls : List (Fin m),
      twoQubitCount (ls.map fun i ↦ ElemGate.h (uhSelWire m n i)) = 0 ∧
      cnotCount (ls.map fun i ↦ ElemGate.h (uhSelWire m n i)) = 0 ∧
      mcryCount (ls.map fun i ↦ ElemGate.h (uhSelWire m n i)) = 0 ∧
      tGateCount (ls.map fun i ↦ ElemGate.h (uhSelWire m n i)) = 0 := by
    intro ls
    induction ls with
    | nil => simp [twoQubitCount_nil, cnotCount_nil, mcryCount_nil, tGateCount_nil]
    | cons a tl ih =>
      simp [twoQubitCount_cons, cnotCount_cons, mcryCount_cons, tGateCount_cons, ih]
  exact haux (List.finRange m)

private lemma hadamard_gate_mulVec_single {N : ℕ} (q : Fin N) (y : Fin N → Bool) :
    elemGateMatrix (.h q) *ᵥ Pi.single y 1 =
      hadamardBool false (y q) • Pi.single (Function.update y q false) 1 +
      hadamardBool true (y q) • Pi.single (Function.update y q true) 1 := by
  rw [hGate_mulVec_single, smul_add, smul_smul]
  cases y q <;> simp [hadamardBool_apply]

private lemma uhDiffusionGates_aux (m n : ℕ) :
    ∀ ls : List (Fin m), ls.Nodup →
      ∀ (v a r : Bool) (ℓ₀ : Fin m → Bool) (j : Fin n → Bool),
        gateListMatrix (ls.map fun i ↦ ElemGate.h (uhSelWire m n i)) *ᵥ
            Pi.single (joinUHScratch m n (v, a, r, ℓ₀, j) (fun _ ↦ false)) 1 =
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin m → Bool ↦ ∀ i : Fin m, i ∉ ls → ℓ i = ℓ₀ i),
            (∏ i ∈ ls.toFinset, hadamardBool (ℓ i) (ℓ₀ i)) •
              Pi.single (joinUHScratch m n (v, a, r, ℓ, j) (fun _ ↦ false)) 1 := by
  intro ls hnd
  induction ls with
  | nil =>
    intro v a r ℓ₀ j
    rw [List.map_nil, gateListMatrix_nil, Matrix.one_mulVec]
    have hflt : Finset.univ.filter (fun ℓ : Fin m → Bool ↦
        ∀ i : Fin m, i ∉ ([] : List (Fin m)) → ℓ i = ℓ₀ i) = {ℓ₀} := by
      ext ℓ; simp [funext_iff]
    rw [hflt]
    simp
  | cons i₀ tl ih =>
    intro v a r ℓ₀ j
    simp only [List.nodup_cons] at hnd
    have hi₀_tl : i₀ ∉ tl := hnd.1
    have htl_nd : tl.Nodup := hnd.2
    rw [List.map_cons, show ElemGate.h (uhSelWire m n i₀) ::
        (tl.map fun i ↦ ElemGate.h (uhSelWire m n i)) =
        [ElemGate.h (uhSelWire m n i₀)] ++
          (tl.map fun i ↦ ElemGate.h (uhSelWire m n i)) by rfl,
      gateListMatrix_append, gateListMatrix_singleton, ← Matrix.mulVec_mulVec,
      hadamard_gate_mulVec_single, update_joinUHScratch_sel, update_joinUHScratch_sel,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ih htl_nd v a r (Function.update ℓ₀ i₀ false) j,
      ih htl_nd v a r (Function.update ℓ₀ i₀ true) j]
    have hsplit : ∀ (b : Bool),
        Finset.univ.filter (fun ℓ : Fin m → Bool ↦ ∀ i : Fin m, i ∉ tl →
          ℓ i = Function.update ℓ₀ i₀ b i) =
        (Finset.univ.filter (fun ℓ : Fin m → Bool ↦
            (∀ i : Fin m, i ∉ i₀ :: tl → ℓ i = ℓ₀ i) ∧ ℓ i₀ = b)) := by
      intro b; ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, not_or]
      constructor
      · intro h
        refine ⟨fun i ⟨hi0, hitl⟩ ↦ ?_, ?_⟩
        · simpa [Function.update_of_ne hi0] using h i hitl
        · simpa [Function.update_self] using h i₀ hi₀_tl
      · rintro ⟨h1, h2⟩ i hitl
        by_cases hi : i = i₀
        · subst hi; simp [h2]
        · rw [Function.update_of_ne hi]; exact h1 i ⟨hi, hitl⟩
    rw [hsplit false, hsplit true]
    have hprod_eq : ∀ (b : Bool) (ℓ : Fin m → Bool),
        ℓ i₀ = b →
        hadamardBool b (ℓ₀ i₀) •
          ((∏ i ∈ tl.toFinset, hadamardBool (ℓ i) (Function.update ℓ₀ i₀ b i)) •
            Pi.single (joinUHScratch m n (v, a, r, ℓ, j) (fun _ ↦ false)) 1) =
          (∏ i ∈ (i₀ :: tl).toFinset, hadamardBool (ℓ i) (ℓ₀ i)) •
            Pi.single (joinUHScratch m n (v, a, r, ℓ, j) (fun _ ↦ false)) 1 := by
      intro b ℓ hℓb
      rw [smul_smul]
      congr 1
      have hsub : ∏ i ∈ tl.toFinset, hadamardBool (ℓ i) (Function.update ℓ₀ i₀ b i) =
          ∏ i ∈ tl.toFinset, hadamardBool (ℓ i) (ℓ₀ i) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i₀ := fun h ↦ hi₀_tl (h ▸ List.mem_toFinset.mp hi)
        rw [Function.update_of_ne hne]
      rw [hsub, List.toFinset_cons, Finset.prod_insert (by simp [hi₀_tl]), hℓb]
    have hsf : ∀ b : Bool,
        hadamardBool b (ℓ₀ i₀) •
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin m → Bool ↦
              (∀ i : Fin m, i ∉ i₀ :: tl → ℓ i = ℓ₀ i) ∧ ℓ i₀ = b),
            (∏ i ∈ tl.toFinset, hadamardBool (ℓ i) (Function.update ℓ₀ i₀ b i)) •
              Pi.single (joinUHScratch m n (v, a, r, ℓ, j) (fun _ ↦ false)) 1 =
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin m → Bool ↦
              (∀ i : Fin m, i ∉ i₀ :: tl → ℓ i = ℓ₀ i) ∧ ℓ i₀ = b),
            (∏ i ∈ (i₀ :: tl).toFinset, hadamardBool (ℓ i) (ℓ₀ i)) •
              Pi.single (joinUHScratch m n (v, a, r, ℓ, j) (fun _ ↦ false)) 1 := by
      intro b
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ hprod_eq b ℓ (Finset.mem_filter.mp hℓ).2.2
    simp only [joinUHScratch_sel]
    rw [hsf false, hsf true]
    have hdisj : Disjoint
        (Finset.univ.filter (fun ℓ : Fin m → Bool ↦
          (∀ i : Fin m, i ∉ i₀ :: tl → ℓ i = ℓ₀ i) ∧ ℓ i₀ = false))
        (Finset.univ.filter (fun ℓ : Fin m → Bool ↦
          (∀ i : Fin m, i ∉ i₀ :: tl → ℓ i = ℓ₀ i) ∧ ℓ i₀ = true)) := by
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      have hf := (Finset.mem_filter.mp h1).2.2
      have ht := (Finset.mem_filter.mp h2).2.2
      rw [hf] at ht; cases ht
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ℓ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases ℓ i₀ <;> simp

theorem uhDiffusionGates_cleanRealizes (m n : ℕ) :
    CleanRealizes m n (uhDiffusion m n) (uhDiffusionGates m n) := by
  rintro ⟨v, a, r, ℓ₀, j⟩
  rw [uhDiffusionGates, uhDiffusionGates_aux m n (List.finRange m) (List.nodup_finRange m)]
  have hflt : Finset.univ.filter (fun ℓ : Fin m → Bool ↦
      ∀ i : Fin m, i ∉ List.finRange m → ℓ i = ℓ₀ i) = Finset.univ := by
    ext ℓ; simp [List.mem_finRange]
  have hto : (List.finRange m).toFinset = Finset.univ := by
    ext i; simp
  rw [hflt, hto]
  have hrhs : ∑ x : UHReg m n,
      uhDiffusion m n x (v, a, r, ℓ₀, j) •
        Pi.single (joinUHScratch m n x (fun _ ↦ false)) 1 =
      ∑ ℓ : Fin m → Bool, (∏ i : Fin m, hadamardBool (ℓ i) (ℓ₀ i)) •
        Pi.single (joinUHScratch m n (v, a, r, ℓ, j) (fun _ ↦ false)) 1 := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single r]
        · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp [uhDiffusion_def, diffusionSel_def, diffusionOp_apply]
          · intro j' _ hj'
            simp [uhDiffusion_def, diffusionSel_def, hj']
          · simp
        · intro r' _ hr'
          refine Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
          simp [uhDiffusion_def, diffusionSel_def, hr']
        · simp
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun r' _ ↦ Finset.sum_eq_zero fun ℓ _ ↦
          Finset.sum_eq_zero fun j' _ ↦ ?_
        simp [uhDiffusion_def, diffusionSel_def, ha']
      · simp
    · intro v' _ hv'
      refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun r' _ ↦
        Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
      simp [uhDiffusion_def, diffusionSel_def, hv']
    · simp
  exact hrhs.symm

/-- Syntactic controlled-$R_y$ gate list realizing `uhOH m n v` (`circuit.tex:395-418`, Fig. 9). -/
noncomputable def uhOHGates {L : ℕ} (m n : ℕ) (v : Fin L → ℝ) :
    List (ElemGate (uhTotalWires m n)) :=
  List.ofFn fun k : Fin L ↦
    .mcry (selCtrls m n (natToBits m k.1)) (uhRWire m n) (2 * Real.arccos (v k))

lemma uhOHGates_counts {L : ℕ} (m n : ℕ) (v : Fin L → ℝ) :
    twoQubitCount (uhOHGates m n v) = L ∧
      cnotCount (uhOHGates m n v) = 0 ∧
      mcryCount (uhOHGates m n v) = L ∧
      tGateCount (uhOHGates m n v) = 0 := by
  have haux : ∀ ks : List (Fin L),
      twoQubitCount (ks.map fun k : Fin L ↦ ElemGate.mcry
          (selCtrls m n (natToBits m k.1)) (uhRWire m n) (2 * Real.arccos (v k))) = ks.length ∧
      cnotCount (ks.map fun k : Fin L ↦ ElemGate.mcry
          (selCtrls m n (natToBits m k.1)) (uhRWire m n) (2 * Real.arccos (v k))) = 0 ∧
      mcryCount (ks.map fun k : Fin L ↦ ElemGate.mcry
          (selCtrls m n (natToBits m k.1)) (uhRWire m n) (2 * Real.arccos (v k))) = ks.length ∧
      tGateCount (ks.map fun k : Fin L ↦ ElemGate.mcry
          (selCtrls m n (natToBits m k.1)) (uhRWire m n) (2 * Real.arccos (v k))) = 0 := by
    intro ks
    induction ks with
    | nil => simp [twoQubitCount_nil, cnotCount_nil, mcryCount_nil, tGateCount_nil]
    | cons a tl ih =>
      simp [twoQubitCount_cons, cnotCount_cons, mcryCount_cons, tGateCount_cons, ih, Nat.add_comm]
  have h := haux (List.finRange L)
  simpa [uhOHGates, List.ofFn_eq_map] using h

private lemma uhOHTerm_cleanRealizes (m n : ℕ) (ℓ₀ : Fin m → Bool) (θ : ℝ) :
    CleanRealizes m n
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 : Matrix Bool Bool ℂ) ⊗ₖ ohTermGate m n ℓ₀ θ))
      [.mcry (selCtrls m n ℓ₀) (uhRWire m n) θ] := by
  rintro ⟨v, a, r, ℓ, j⟩
  have hlhs : gateListMatrix [.mcry (selCtrls m n ℓ₀) (uhRWire m n) θ] *ᵥ
      Pi.single (joinUHScratch m n (v, a, r, ℓ, j) (fun _ ↦ false)) 1 =
      (if ℓ = ℓ₀ then
        rotYBool θ false r • Pi.single (joinUHScratch m n (v, a, false, ℓ, j) (fun _ ↦ false)) 1 +
          rotYBool θ true r • Pi.single (joinUHScratch m n (v, a, true, ℓ, j) (fun _ ↦ false)) 1
      else Pi.single (joinUHScratch m n (v, a, r, ℓ, j) (fun _ ↦ false)) 1) := by
    rw [gateListMatrix_singleton,
      mcryGate_mulVec_single _ _ _ (uhWire_not_mem_selCtrls m n ℓ₀).2.2.1,
      joinUHScratch_r, update_joinUHScratch_r, update_joinUHScratch_r]
    by_cases hℓ : ℓ = ℓ₀
    · have hsel : ∀ p ∈ selCtrls m n ℓ₀,
          joinUHScratch m n (v, a, r, ℓ, j) (fun _ ↦ false) p.1 = p.2 :=
        (selCtrls_eval_iff m n ℓ₀ v a r ℓ j (fun _ ↦ false)).mpr hℓ
      simp only [eq_true hsel, eq_true hℓ, ↓reduceIte]
    · have hsel : ¬ ∀ p ∈ selCtrls m n ℓ₀,
          joinUHScratch m n (v, a, r, ℓ, j) (fun _ ↦ false) p.1 = p.2 :=
        fun h ↦ hℓ ((selCtrls_eval_iff m n ℓ₀ v a r ℓ j (fun _ ↦ false)).mp h)
      simp only [eq_false hsel, eq_false hℓ, ↓reduceIte]
  rw [hlhs]
  have hrhs : ∑ x : UHReg m n,
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 : Matrix Bool Bool ℂ) ⊗ₖ ohTermGate m n ℓ₀ θ))
          x (v, a, r, ℓ, j) •
        Pi.single (joinUHScratch m n x (fun _ ↦ false)) 1 =
      (if ℓ = ℓ₀ then
        rotYBool θ false r • Pi.single (joinUHScratch m n (v, a, false, ℓ, j) (fun _ ↦ false)) 1 +
          rotYBool θ true r • Pi.single (joinUHScratch m n (v, a, true, ℓ, j) (fun _ ↦ false)) 1
      else Pi.single (joinUHScratch m n (v, a, r, ℓ, j) (fun _ ↦ false)) 1) := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_add false true (by decide)]
        · have hf : ∀ b : Bool,
              ∑ ℓ' : Fin m → Bool, ∑ j' : Fin n → Bool,
                ((1 : Matrix Bool Bool ℂ) ⊗ₖ
                  ((1 : Matrix Bool Bool ℂ) ⊗ₖ ohTermGate m n ℓ₀ θ))
                  (v, a, b, ℓ', j') (v, a, r, ℓ, j) •
                Pi.single (joinUHScratch m n (v, a, b, ℓ', j') (fun _ ↦ false)) 1 =
              (if ℓ = ℓ₀ then rotYBool θ b r else (1 : Matrix Bool Bool ℂ) b r) •
                Pi.single (joinUHScratch m n (v, a, b, ℓ, j) (fun _ ↦ false)) 1 := by
            intro b
            rw [Finset.sum_eq_single ℓ]
            · rw [Finset.sum_eq_single j]
              · simp [ohTermGate_apply]
              · intro j' _ hj'
                simp [ohTermGate_apply, hj']
              · simp
            · intro ℓ' _ hℓ'
              refine Finset.sum_eq_zero fun j' _ ↦ ?_
              simp [ohTermGate_apply, hℓ']
            · simp
          rw [hf false, hf true]
          by_cases hℓ : ℓ = ℓ₀
          · simp [hℓ]
          · simp only [eq_false hℓ, ite_false]
            cases r <;> simp
        · rintro r' _ ⟨hr0, hr1⟩; cases r' <;> simp_all
        · simp
        · simp
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun r' _ ↦ Finset.sum_eq_zero fun ℓ' _ ↦
          Finset.sum_eq_zero fun j' _ ↦ ?_
        simp [Matrix.one_apply, ha']
      · simp
    · intro v' _ hv'
      refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun r' _ ↦
        Finset.sum_eq_zero fun ℓ' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
      simp [Matrix.one_apply, hv']
    · simp
  exact hrhs.symm

theorem uhOHGates_cleanRealizes {L : ℕ} (m n : ℕ) (v : Fin L → ℝ) :
    CleanRealizes m n (uhOH m n v) (uhOHGates m n v) := by
  let ps : List (Matrix (UHReg m n) (UHReg m n) ℂ × List (ElemGate (uhTotalWires m n))) :=
    List.ofFn fun k : Fin L ↦
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ
            ohTermGate m n (natToBits m k.1) (2 * Real.arccos (v k))),
        [.mcry (selCtrls m n (natToBits m k.1)) (uhRWire m n) (2 * Real.arccos (v k))])
  have hps := CleanRealizes.reverse_prod_flatten ps fun p hp ↦ by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    exact uhOHTerm_cleanRealizes m n (natToBits m k.1) (2 * Real.arccos (v k))
  have hgs : (ps.map Prod.snd).flatten = uhOHGates m n v := by
    simp only [ps, uhOHGates, List.ofFn_eq_map, List.map_map, Function.comp_def]
    induction (List.finRange L) with
    | nil => simp
    | cons a tl ih => simp [ih]
  have hmat : (ps.map Prod.fst).reverse.prod = uhOH m n v := by
    rw [uhOH_def, ohCircuit_def]
    have hlift : ∀ ls : List (Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
          (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ),
        (ls.map fun M ↦ (1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 : Matrix Bool Bool ℂ) ⊗ₖ M)).prod =
          (1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 : Matrix Bool Bool ℂ) ⊗ₖ ls.prod) := by
      intro ls
      induction ls with
      | nil => simp
      | cons M tl ih =>
        simp only [List.map_cons, List.prod_cons, ih]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hl := hlift (List.ofFn fun k : Fin L ↦
      ohTermGate m n (natToBits m k.1) (2 * Real.arccos (v k))).reverse
    have hmap : ps.map Prod.fst =
        (List.ofFn fun k : Fin L ↦
          ohTermGate m n (natToBits m k.1) (2 * Real.arccos (v k))).map
          (fun M ↦ (1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 : Matrix Bool Bool ℂ) ⊗ₖ M)) := by
      simp [ps, List.ofFn_eq_map, Function.comp_def]
    rw [hmap, ← List.map_reverse, hl]
  rwa [hmat, hgs] at hps

/-! ### 3. Literal vs. repaired $O_C$ block-level and complete syntactic gate lists -/

private noncomputable def liftOC {m n : ℕ} (M : Matrix (OCReg m n) (OCReg m n) ℂ) :
    Matrix (UHReg m n) (UHReg m n) ℂ :=
  ((1 : Matrix Bool Bool ℂ) ⊗ₖ M).reindex (uhOCEquiv m n) (uhOCEquiv m n)

private lemma liftOC_mul {m n : ℕ} (A B : Matrix (OCReg m n) (OCReg m n) ℂ) :
    liftOC (A * B) = liftOC A * liftOC B := by
  ext ⟨v₁, a₁, r₁, ℓ₁, j₁⟩ ⟨v₂, a₂, r₂, ℓ₂, j₂⟩
  simp only [liftOC, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    uhOCEquiv_symm_apply]
  trans ∑ k : Bool × OCReg m n,
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ A) (r₁, (v₁, a₁, ℓ₁, j₁)) k *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ B) k (r₂, (v₂, a₂, ℓ₂, j₂))
  · rw [← Matrix.mul_apply, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  · exact (Fintype.sum_equiv (uhOCEquiv m n).symm _ _ (fun _ ↦ rfl)).symm

private lemma liftOC_pauliXVal_mulVec_single (m n : ℕ) (v a r : Bool)
    (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    liftOC (pauliXVal m n) *ᵥ Pi.single (v, a, r, ℓ, j) 1 =
      Pi.single (!v, a, r, ℓ, j) 1 := by
  ext ⟨v', a', r', ℓ', j'⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply, liftOC, Matrix.reindex_apply,
    Matrix.submatrix_apply, uhOCEquiv_symm_apply, uhOCEquiv_symm_apply, Matrix.kronecker_apply,
    Matrix.one_apply]
  have hpe : pauliXVal m n (v', a', ℓ', j') (v, a, ℓ, j) =
      (pauliXVal m n *ᵥ Pi.single (v, a, ℓ, j) 1) (v', a', ℓ', j') := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hpe, pauliXVal_mulVec_single]
  simp only [Pi.single_apply, Prod.ext_iff]
  split_ifs <;> simp_all

/-- Syntactic gate list for diagonal $U_\ell$ (`uBlockDiag m n ℓ₀ p`). -/
def uBlockDiagGates (m n : ℕ) (ℓ₀ : Fin m → Bool) (p : Fin n) :
    List (ElemGate (uhTotalWires m n)) :=
  mcxGates (uhTotalWires m n) ((uhJWire m n p, true) :: selCtrls m n ℓ₀)
    (uhVWire m n) (scratchList m n)

/-- Syntactic gate list for off-diagonal Slice 1 (`uOffGate1 m n ℓ₀ p q`). -/
def uOffGate1Gates (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    List (ElemGate (uhTotalWires m n)) :=
  mcxGates (uhTotalWires m n)
    ((uhVWire m n, true) :: (uhJWire m n p, false) :: (uhJWire m n q, true) :: selCtrls m n ℓ₀)
    (uhAWire m n) (scratchList m n)

/-- Syntactic 2-CNOT gate list for off-diagonal Slice 2
(`cnotAToFock m n q * cnotAToFock m n p`). -/
def uOffTwoCNOTGates (m n : ℕ) (p q : Fin n) : List (ElemGate (uhTotalWires m n)) :=
  [.cnot (uhAWire m n) (uhJWire m n p), .cnot (uhAWire m n) (uhJWire m n q)]

/-- Syntactic 1-CNOT gate list for off-diagonal Slice 3 (`uOffGate3 m n`). -/
def uOffGate3Gates (m n : ℕ) : List (ElemGate (uhTotalWires m n)) :=
  [.cnot (uhAWire m n) (uhVWire m n)]

/-- Syntactic gate list for repaired off-diagonal Slice 4 (`uOffGate4 m n ℓ₀`). -/
def uOffGate4Gates (m n : ℕ) (ℓ₀ : Fin m → Bool) : List (ElemGate (uhTotalWires m n)) :=
  mcxGates (uhTotalWires m n) ((uhVWire m n, false) :: selCtrls m n ℓ₀)
    (uhAWire m n) (scratchList m n)

/-- Syntactic 1-CNOT gate list for literal Figure 6 Slice 4 (`uOffGate4Literal m n`). -/
def uOffGate4LiteralGates (m n : ℕ) : List (ElemGate (uhTotalWires m n)) :=
  [.x (uhVWire m n), .cnot (uhVWire m n) (uhAWire m n), .x (uhVWire m n)]

/-- Syntactic gate list for repaired two-CNOT off-diagonal $U_\ell$ block. -/
def uBlockOffDiagTwoCNOTGates (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    List (ElemGate (uhTotalWires m n)) :=
  uOffGate1Gates m n ℓ₀ p q ++ uOffTwoCNOTGates m n p q ++ uOffGate3Gates m n ++
    uOffGate4Gates m n ℓ₀

/-- Syntactic gate list for literal Figure 6 two-CNOT off-diagonal $U_\ell$ block. -/
def uBlockOffDiagTwoCNOTLiteralGates (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    List (ElemGate (uhTotalWires m n)) :=
  uOffGate1Gates m n ℓ₀ p q ++ uOffTwoCNOTGates m n p q ++ uOffGate3Gates m n ++
    uOffGate4LiteralGates m n

/-- Unified syntactic gate list for repaired `uBlockTwoCNOT m n ℓ₀ p q`. -/
def uBlockTwoCNOTGates (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    List (ElemGate (uhTotalWires m n)) :=
  if p = q then uBlockDiagGates m n ℓ₀ p else uBlockOffDiagTwoCNOTGates m n ℓ₀ p q

/-- Unified syntactic gate list for literal Figure 6 `uBlockTwoCNOTLiteral m n ℓ₀ p q`. -/
def uBlockTwoCNOTLiteralGates (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    List (ElemGate (uhTotalWires m n)) :=
  if p = q then uBlockDiagGates m n ℓ₀ p else uBlockOffDiagTwoCNOTLiteralGates m n ℓ₀ p q

/-- Literal Figure 6 Slice-4 variant of `uBlockOffDiagTwoCNOT` (`circuit.tex:214-218, 592`). -/
def uBlockOffDiagTwoCNOTLiteral (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    Matrix (OCReg m n) (OCReg m n) ℂ :=
  uOffGate4Literal m n * uOffGate3 m n * (cnotAToFock m n q * cnotAToFock m n p) *
    uOffGate1 m n ℓ₀ p q

/-- Unified literal Figure 6/7 two-CNOT $U_\ell$ block. -/
def uBlockTwoCNOTLiteral (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    Matrix (OCReg m n) (OCReg m n) ℂ :=
  if p = q then uBlockDiag m n ℓ₀ p else uBlockOffDiagTwoCNOTLiteral m n ℓ₀ p q

/-- Literal Figure 6 Slice-4 $O_C$ circuit with two-CNOT controlled swaps. -/
def ocGateCircuitTwoCNOTLiteral {L : ℕ} (m n : ℕ) (terms : Fin L → Fin n × Fin n) :
    Matrix (OCReg m n) (OCReg m n) ℂ :=
  (List.ofFn fun k : Fin L ↦
    uBlockTwoCNOTLiteral m n (natToBits m k.1) (terms k).1 (terms k).2).reverse.prod *
      pauliXVal m n

/-- Complete circuit $U_{\mathcal{H}}$ using literal Figure 6 Slice 4 (`circuit.tex:592`). -/
noncomputable def uhCompleteCircuitTwoCNOTLiteral {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) : Matrix (UHReg m n) (UHReg m n) ℂ :=
  uhDiffusion m n * (((1 : Matrix Bool Bool ℂ) ⊗ₖ ocGateCircuitTwoCNOTLiteral m n terms).reindex
    (uhOCEquiv m n) (uhOCEquiv m n)) * uhOH m n v * uhDiffusion m n

/-- Complete syntactic gate list realizing `uhCompleteCircuitTwoCNOT m n terms v`. -/
noncomputable def completeCircuitTwoCNOTGates {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) :
    List (ElemGate (uhTotalWires m n)) :=
  uhDiffusionGates m n ++ uhOHGates m n v ++ [.x (uhVWire m n)] ++
    (List.ofFn fun k : Fin L ↦
      uBlockTwoCNOTGates m n (natToBits m k.1) (terms k).1 (terms k).2).flatten ++
    uhDiffusionGates m n

/-- Complete syntactic gate list realizing literal Figure 6 `uhCompleteCircuitTwoCNOTLiteral`
(`circuit.tex:592`). -/
noncomputable def completeCircuitTwoCNOTLiteralGates {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) :
    List (ElemGate (uhTotalWires m n)) :=
  uhDiffusionGates m n ++ uhOHGates m n v ++ [.x (uhVWire m n)] ++
    (List.ofFn fun k : Fin L ↦
      uBlockTwoCNOTLiteralGates m n (natToBits m k.1) (terms k).1 (terms k).2).flatten ++
    uhDiffusionGates m n

private lemma liftOC_perm_cleanRealizes {m n : ℕ} {M : Matrix (OCReg m n) (OCReg m n) ℂ}
    {gs : List (ElemGate (uhTotalWires m n))} (f : OCReg m n → OCReg m n)
    (hM : ∀ v a ℓ j, M *ᵥ Pi.single (v, a, ℓ, j) 1 = Pi.single (f (v, a, ℓ, j)) 1)
    (hgs : ∀ v a r ℓ j,
      gateListMatrix gs *ᵥ Pi.single (joinUHScratch m n (v, a, r, ℓ, j) (fun _ ↦ false)) 1 =
        let p := f (v, a, ℓ, j)
        Pi.single (joinUHScratch m n (p.1, p.2.1, r, p.2.2.1, p.2.2.2) (fun _ ↦ false)) 1) :
    CleanRealizes m n (liftOC M) gs := by
  refine CleanRealizes.of_perm
    (fun ⟨v, a, r, ℓ, j⟩ ↦
      let p := f (v, a, ℓ, j)
      (p.1, p.2.1, r, p.2.2.1, p.2.2.2)) ?_ ?_
  · rintro ⟨v, a, r, ℓ, j⟩
    ext ⟨v', a', r', ℓ', j'⟩
    rw [Matrix.mulVec_single_one, Matrix.col_apply, liftOC, Matrix.reindex_apply,
      Matrix.submatrix_apply, uhOCEquiv_symm_apply, uhOCEquiv_symm_apply, Matrix.kronecker_apply,
      Matrix.one_apply]
    have hMe : M (v', a', ℓ', j') (v, a, ℓ, j) =
        (M *ᵥ Pi.single (v, a, ℓ, j) 1) (v', a', ℓ', j') := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    rw [hMe, hM v a ℓ j]
    simp [Pi.single_apply, Prod.ext_iff]
    aesop
  · rintro ⟨v, a, r, ℓ, j⟩; exact hgs v a r ℓ j

private lemma uBlockDiagGates_cleanRealizes (m n : ℕ) (ℓ₀ : Fin m → Bool) (p : Fin n) :
    CleanRealizes m n (liftOC (uBlockDiag m n ℓ₀ p)) (uBlockDiagGates m n ℓ₀ p) := by
  refine liftOC_perm_cleanRealizes
    (fun ⟨v, a, ℓ, j⟩ ↦ (if ℓ = ℓ₀ ∧ j p = true then !v else v, a, ℓ, j))
    (fun v a ℓ j ↦ uBlockDiag_mulVec_single m n ℓ₀ p v a ℓ j) ?_
  intro v a r ℓ j
  have hd := uhWire_disjoint m n
  have hnm := uhWire_not_mem_selCtrls m n ℓ₀
  have hnsc := uhWire_not_mem_scratchList m n
  have hnd : (((uhJWire m n p, true) :: selCtrls m n ℓ₀).map Prod.fst).Nodup := by
    simp [hnm.2.2.2.1 p, selCtrls_nodup]
  have hv_cs : uhVWire m n ∉ ((uhJWire m n p, true) :: selCtrls m n ℓ₀).map Prod.fst := by
    simp [hd.2.2.2.2.2.2.1 p, hnm.1]
  have hdisj : List.Disjoint (((uhJWire m n p, true) :: selCtrls m n ℓ₀).map Prod.fst)
      (scratchList m n) := by
    intro w hw1 hw2
    simp only [List.map_cons, List.mem_cons] at hw1
    rcases hw1 with rfl | hw1'
    · exact hnsc.2.2.2 p hw2
    · exact hnm.2.2.2.2 hw1' hw2
  have hlen : ((uhJWire m n p, true) :: selCtrls m n ℓ₀).length - 2 ≤ (scratchList m n).length := by
    simp; omega
  rw [uBlockDiagGates, mcxGates_mulVec_single _ _ _ hnd (scratchList_nodup m n) hv_cs hnsc.1 hdisj
    hlen _ (fun s hs ↦ by
      rw [mem_scratchList_iff] at hs; rcases hs with ⟨k, rfl⟩; simp)]
  have hcond : (∀ q ∈ ((uhJWire m n p, true) :: selCtrls m n ℓ₀),
      joinUHScratch m n (v, a, r, ℓ, j) (fun _ ↦ false) q.1 = q.2) ↔ (ℓ = ℓ₀ ∧ j p = true) := by
    simp only [List.forall_mem_cons, joinUHScratch_j, selCtrls_eval_iff]
    tauto
  simp only [hcond]
  split_ifs with hc
  · simp [update_joinUHScratch_v]
  · rfl

private lemma uOffGate1Gates_cleanRealizes (m n : ℕ) (ℓ₀ : Fin m → Bool) {p q : Fin n}
    (hpq : p ≠ q) :
    CleanRealizes m n (liftOC (uOffGate1 m n ℓ₀ p q)) (uOffGate1Gates m n ℓ₀ p q) := by
  refine liftOC_perm_cleanRealizes
    (fun ⟨v, a, ℓ, j⟩ ↦ (v, if v = true ∧ ℓ = ℓ₀ ∧ j p = false ∧ j q = true then !a else a, ℓ, j))
    (fun v a ℓ j ↦ uOffGate1_mulVec_single m n ℓ₀ p q v a ℓ j) ?_
  intro v a r ℓ j
  have hd := uhWire_disjoint m n
  have hnm := uhWire_not_mem_selCtrls m n ℓ₀
  have hnsc := uhWire_not_mem_scratchList m n
  have hjpq : uhJWire m n p ≠ uhJWire m n q := (uhJWire_injective m n).ne hpq
  have hnd : (((uhVWire m n, true) :: (uhJWire m n p, false) :: (uhJWire m n q, true) ::
      selCtrls m n ℓ₀).map Prod.fst).Nodup := by
    simp [hd.2.2.2.2.2.2.1 p, hd.2.2.2.2.2.2.1 q, hnm.1, hjpq, hnm.2.2.2.1 p,
      hnm.2.2.2.1 q, selCtrls_nodup]
  have ha_cs : uhAWire m n ∉ ((uhVWire m n, true) :: (uhJWire m n p, false) ::
      (uhJWire m n q, true) :: selCtrls m n ℓ₀).map Prod.fst := by
    simp [hd.1.symm, hd.2.2.2.2.2.2.2.1 p, hd.2.2.2.2.2.2.2.1 q, hnm.2.1]
  have hdisj : List.Disjoint (((uhVWire m n, true) :: (uhJWire m n p, false) ::
      (uhJWire m n q, true) :: selCtrls m n ℓ₀).map Prod.fst) (scratchList m n) := by
    intro w hw1 hw2
    simp only [List.map_cons, List.mem_cons] at hw1
    rcases hw1 with rfl | rfl | rfl | hw1'
    · exact hnsc.1 hw2
    · exact hnsc.2.2.2 p hw2
    · exact hnsc.2.2.2 q hw2
    · exact hnm.2.2.2.2 hw1' hw2
  have hlen : ((uhVWire m n, true) :: (uhJWire m n p, false) :: (uhJWire m n q, true) ::
      selCtrls m n ℓ₀).length - 2 ≤ (scratchList m n).length := by simp
  rw [uOffGate1Gates, mcxGates_mulVec_single _ _ _ hnd (scratchList_nodup m n) ha_cs hnsc.2.1 hdisj
    hlen _ (fun s hs ↦ by
      rw [mem_scratchList_iff] at hs; rcases hs with ⟨k, rfl⟩; simp)]
  have hcond : (∀ c ∈ ((uhVWire m n, true) :: (uhJWire m n p, false) :: (uhJWire m n q, true) ::
      selCtrls m n ℓ₀), joinUHScratch m n (v, a, r, ℓ, j) (fun _ ↦ false) c.1 = c.2) ↔
      (v = true ∧ ℓ = ℓ₀ ∧ j p = false ∧ j q = true) := by
    simp only [List.forall_mem_cons, joinUHScratch_v, joinUHScratch_j, selCtrls_eval_iff]
    tauto
  simp only [hcond]
  split_ifs with hc
  · simp [update_joinUHScratch_a]
  · rfl

private lemma uOffTwoCNOTGates_cleanRealizes (m n : ℕ) (p q : Fin n) :
    CleanRealizes m n (liftOC (cnotAToFock m n q * cnotAToFock m n p))
      (uOffTwoCNOTGates m n p q) := by
  refine liftOC_perm_cleanRealizes
    (fun ⟨v, a, ℓ, j⟩ ↦
      let j₁ := if a = true then Function.update j p (!j p) else j
      (v, a, ℓ, if a = true then Function.update j₁ q (!j₁ q) else j₁)) ?_ ?_
  · intro v a ℓ j
    rw [← Matrix.mulVec_mulVec, cnotAToFock_mulVec_single, cnotAToFock_mulVec_single]
  · intro v a r ℓ j
    have hd := uhWire_disjoint m n
    rw [uOffTwoCNOTGates, show [ElemGate.cnot (uhAWire m n) (uhJWire m n p),
        ElemGate.cnot (uhAWire m n) (uhJWire m n q)] =
        [ElemGate.cnot (uhAWire m n) (uhJWire m n p)] ++
          [ElemGate.cnot (uhAWire m n) (uhJWire m n q)] by rfl,
      gateListMatrix_append, gateListMatrix_singleton, gateListMatrix_singleton,
      ← Matrix.mulVec_mulVec, cnotGate_mulVec_single (hd.2.2.2.2.2.2.2.1 p),
      joinUHScratch_a, joinUHScratch_j]
    cases a
    · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, update_joinUHScratch_j,
        Function.update_eq_self, cnotGate_mulVec_single (hd.2.2.2.2.2.2.2.1 q), joinUHScratch_a,
        joinUHScratch_j]
    · simp only [Bool.true_xor, ↓reduceIte, update_joinUHScratch_j,
        cnotGate_mulVec_single (hd.2.2.2.2.2.2.2.1 q), joinUHScratch_a, joinUHScratch_j]

private lemma uOffGate3Gates_cleanRealizes (m n : ℕ) :
    CleanRealizes m n (liftOC (uOffGate3 m n)) (uOffGate3Gates m n) := by
  refine liftOC_perm_cleanRealizes
    (fun ⟨v, a, ℓ, j⟩ ↦ (if a = true then !v else v, a, ℓ, j))
    (fun v a ℓ j ↦ uOffGate3_mulVec_single m n v a ℓ j) ?_
  intro v a r ℓ j
  have hd := uhWire_disjoint m n
  rw [uOffGate3Gates, gateListMatrix_singleton, cnotGate_mulVec_single hd.1.symm,
    joinUHScratch_a, joinUHScratch_v, update_joinUHScratch_v]
  cases a <;> simp

private lemma uOffGate4Gates_cleanRealizes (m n : ℕ) (ℓ₀ : Fin m → Bool) :
    CleanRealizes m n (liftOC (uOffGate4 m n ℓ₀)) (uOffGate4Gates m n ℓ₀) := by
  refine liftOC_perm_cleanRealizes
    (fun ⟨v, a, ℓ, j⟩ ↦ (v, if v = false ∧ ℓ = ℓ₀ then !a else a, ℓ, j))
    (fun v a ℓ j ↦ uOffGate4_mulVec_single m n ℓ₀ v a ℓ j) ?_
  intro v a r ℓ j
  have hd := uhWire_disjoint m n
  have hnm := uhWire_not_mem_selCtrls m n ℓ₀
  have hnsc := uhWire_not_mem_scratchList m n
  have hnd : (((uhVWire m n, false) :: selCtrls m n ℓ₀).map Prod.fst).Nodup := by
    simp [hnm.1, selCtrls_nodup]
  have ha_cs : uhAWire m n ∉ ((uhVWire m n, false) :: selCtrls m n ℓ₀).map Prod.fst := by
    simp [hd.1.symm, hnm.2.1]
  have hdisj : List.Disjoint (((uhVWire m n, false) :: selCtrls m n ℓ₀).map Prod.fst)
      (scratchList m n) := by
    intro w hw1 hw2
    simp only [List.map_cons, List.mem_cons] at hw1
    rcases hw1 with rfl | hw1'
    · exact hnsc.1 hw2
    · exact hnm.2.2.2.2 hw1' hw2
  have hlen : ((uhVWire m n, false) :: selCtrls m n ℓ₀).length - 2 ≤ (scratchList m n).length := by
    simp; omega
  rw [uOffGate4Gates, mcxGates_mulVec_single _ _ _ hnd (scratchList_nodup m n) ha_cs hnsc.2.1 hdisj
    hlen _ (fun s hs ↦ by
      rw [mem_scratchList_iff] at hs; rcases hs with ⟨k, rfl⟩; simp)]
  have hcond : (∀ c ∈ ((uhVWire m n, false) :: selCtrls m n ℓ₀),
      joinUHScratch m n (v, a, r, ℓ, j) (fun _ ↦ false) c.1 = c.2) ↔
      (v = false ∧ ℓ = ℓ₀) := by
    simp only [List.forall_mem_cons, joinUHScratch_v, selCtrls_eval_iff]
  simp only [hcond]
  split_ifs with hc
  · simp [update_joinUHScratch_a]
  · rfl

private lemma uOffGate4LiteralGates_cleanRealizes (m n : ℕ) :
    CleanRealizes m n (liftOC (uOffGate4Literal m n)) (uOffGate4LiteralGates m n) := by
  refine liftOC_perm_cleanRealizes
    (fun ⟨v, a, ℓ, j⟩ ↦ (v, if v = false then !a else a, ℓ, j))
    (fun v a ℓ j ↦ uOffGate4Literal_mulVec_single m n v a ℓ j) ?_
  intro v a r ℓ j
  have hd := uhWire_disjoint m n
  rw [uOffGate4LiteralGates, show [ElemGate.x (uhVWire m n),
      ElemGate.cnot (uhVWire m n) (uhAWire m n), ElemGate.x (uhVWire m n)] =
      [ElemGate.x (uhVWire m n)] ++ [ElemGate.cnot (uhVWire m n) (uhAWire m n)] ++
        [ElemGate.x (uhVWire m n)] by rfl,
    gateListMatrix_append, gateListMatrix_append, gateListMatrix_singleton,
    gateListMatrix_singleton, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    xGate_mulVec_single, joinUHScratch_v, update_joinUHScratch_v,
    cnotGate_mulVec_single hd.1, joinUHScratch_v, joinUHScratch_a,
    update_joinUHScratch_a, xGate_mulVec_single, joinUHScratch_v, update_joinUHScratch_v]
  cases v <;> cases a <;> simp

private lemma uBlockTwoCNOTGates_cleanRealizes (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    CleanRealizes m n (liftOC (uBlockTwoCNOT m n ℓ₀ p q))
      (uBlockTwoCNOTGates m n ℓ₀ p q) := by
  by_cases hpq : p = q
  · subst hpq
    simp only [uBlockTwoCNOT_def, uBlockTwoCNOTGates, ↓reduceIte]
    exact uBlockDiagGates_cleanRealizes m n ℓ₀ p
  · simp only [uBlockTwoCNOT_def, uBlockTwoCNOTGates, hpq, ↓reduceIte, uBlockOffDiagTwoCNOT_def,
      uBlockOffDiagTwoCNOTGates]
    rw [liftOC_mul, liftOC_mul, liftOC_mul]
    simp only [Matrix.mul_assoc]
    exact CleanRealizes.mul
      (CleanRealizes.mul
        (CleanRealizes.mul
          (uOffGate1Gates_cleanRealizes m n ℓ₀ hpq)
          (uOffTwoCNOTGates_cleanRealizes m n p q))
        (uOffGate3Gates_cleanRealizes m n))
      (uOffGate4Gates_cleanRealizes m n ℓ₀)

private lemma uBlockTwoCNOTLiteralGates_cleanRealizes (m n : ℕ) (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    CleanRealizes m n (liftOC (uBlockTwoCNOTLiteral m n ℓ₀ p q))
      (uBlockTwoCNOTLiteralGates m n ℓ₀ p q) := by
  by_cases hpq : p = q
  · subst hpq
    simp only [uBlockTwoCNOTLiteral, uBlockTwoCNOTLiteralGates, ↓reduceIte]
    exact uBlockDiagGates_cleanRealizes m n ℓ₀ p
  · simp only [uBlockTwoCNOTLiteral, uBlockTwoCNOTLiteralGates, hpq, ↓reduceIte,
      uBlockOffDiagTwoCNOTLiteral, uBlockOffDiagTwoCNOTLiteralGates]
    rw [liftOC_mul, liftOC_mul, liftOC_mul]
    simp only [Matrix.mul_assoc]
    exact CleanRealizes.mul
      (CleanRealizes.mul
        (CleanRealizes.mul
          (uOffGate1Gates_cleanRealizes m n ℓ₀ hpq)
          (uOffTwoCNOTGates_cleanRealizes m n p q))
        (uOffGate3Gates_cleanRealizes m n))
      (uOffGate4LiteralGates_cleanRealizes m n)

private lemma ocGateCircuit_list_cleanRealizes {L : ℕ} (m n : ℕ)
    (blocks : Fin L → Matrix (OCReg m n) (OCReg m n) ℂ)
    (gateLists : Fin L → List (ElemGate (uhTotalWires m n)))
    (hblocks : ∀ k : Fin L, CleanRealizes m n (liftOC (blocks k)) (gateLists k)) :
    CleanRealizes m n (liftOC ((List.ofFn blocks).reverse.prod * pauliXVal m n))
      ([.x (uhVWire m n)] ++ (List.ofFn gateLists).flatten) := by
  have hx : CleanRealizes m n (liftOC (pauliXVal m n)) [.x (uhVWire m n)] :=
    CleanRealizes.of_perm (fun ⟨v, a, r, ℓ, j⟩ ↦ (!v, a, r, ℓ, j))
      (fun ⟨v, a, r, ℓ, j⟩ ↦ liftOC_pauliXVal_mulVec_single m n v a r ℓ j)
      (fun ⟨v, a, r, ℓ, j⟩ ↦ by
        rw [gateListMatrix_singleton, xGate_mulVec_single, joinUHScratch_v,
          update_joinUHScratch_v])
  let ps : List (Matrix (UHReg m n) (UHReg m n) ℂ × List (ElemGate (uhTotalWires m n))) :=
    List.ofFn fun k : Fin L ↦ (liftOC (blocks k), gateLists k)
  have hps := CleanRealizes.reverse_prod_flatten ps fun p hp ↦ by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp; exact hblocks k
  have hmat : (ps.map Prod.fst).reverse.prod = liftOC (List.ofFn blocks).reverse.prod := by
    have hlift : ∀ ls : List (Matrix (OCReg m n) (OCReg m n) ℂ),
        (ls.map liftOC).prod = liftOC ls.prod := by
      intro ls
      induction ls with
      | nil =>
        simp only [List.map_nil, List.prod_nil, liftOC]
        ext ⟨v₁, a₁, r₁, ℓ₁, j₁⟩ ⟨v₂, a₂, r₂, ℓ₂, j₂⟩
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, uhOCEquiv_symm_apply,
          Matrix.kronecker_apply, Matrix.one_apply, Prod.ext_iff]
        split_ifs <;> simp_all
      | cons M tl ih => simp [List.map_cons, List.prod_cons, ih, liftOC_mul]
    have h := hlift (List.ofFn blocks).reverse
    rw [List.map_reverse] at h
    have hmap : ps.map Prod.fst = (List.ofFn blocks).map liftOC := by
      simp [ps, List.ofFn_eq_map, Function.comp_def]
    rw [hmap, h]
  have hgs : (ps.map Prod.snd).flatten = (List.ofFn gateLists).flatten := by
    simp [ps, List.ofFn_eq_map, Function.comp_def]
  rw [hmat, hgs] at hps
  rw [liftOC_mul]
  exact CleanRealizes.mul hx hps

private lemma ocGateCircuitTwoCNOTGates_cleanRealizes {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) :
    CleanRealizes m n (liftOC (ocGateCircuitTwoCNOT m n terms))
      ([.x (uhVWire m n)] ++
        (List.ofFn fun k : Fin L ↦
          uBlockTwoCNOTGates m n (natToBits m k.1) (terms k).1 (terms k).2).flatten) := by
  rw [ocGateCircuitTwoCNOT_def]
  exact ocGateCircuit_list_cleanRealizes m n _ _ fun k ↦
    uBlockTwoCNOTGates_cleanRealizes m n (natToBits m k.1) (terms k).1 (terms k).2

private lemma ocGateCircuitTwoCNOTLiteralGates_cleanRealizes {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) :
    CleanRealizes m n (liftOC (ocGateCircuitTwoCNOTLiteral m n terms))
      ([.x (uhVWire m n)] ++
        (List.ofFn fun k : Fin L ↦
          uBlockTwoCNOTLiteralGates m n (natToBits m k.1) (terms k).1 (terms k).2).flatten) := by
  rw [ocGateCircuitTwoCNOTLiteral]
  exact ocGateCircuit_list_cleanRealizes m n _ _ fun k ↦
    uBlockTwoCNOTLiteralGates_cleanRealizes m n (natToBits m k.1) (terms k).1 (terms k).2

private lemma completeCircuit_cleanRealizes_aux {L : ℕ} (m n : ℕ) (v : Fin L → ℝ)
    (blocks : Fin L → Matrix (OCReg m n) (OCReg m n) ℂ)
    (gateLists : Fin L → List (ElemGate (uhTotalWires m n)))
    (hblocks : ∀ k : Fin L, CleanRealizes m n (liftOC (blocks k)) (gateLists k)) :
    let U : Matrix (UHReg m n) (UHReg m n) ℂ :=
      uhDiffusion m n * (((1 : Matrix Bool Bool ℂ) ⊗ₖ
        ((List.ofFn blocks).reverse.prod * pauliXVal m n)).reindex
        (uhOCEquiv m n) (uhOCEquiv m n)) * uhOH m n v * uhDiffusion m n
    let gs : List (ElemGate (uhTotalWires m n)) :=
      uhDiffusionGates m n ++ uhOHGates m n v ++ [.x (uhVWire m n)] ++
        (List.ofFn gateLists).flatten ++ uhDiffusionGates m n
    gateListMatrix gs ∈ Matrix.unitaryGroup (Fin (uhTotalWires m n) → Bool) ℂ ∧
      CleanRealizes m n U gs := by
  refine ⟨gateListMatrix_mem_unitaryGroup _, ?_⟩
  have hlist :
      uhDiffusionGates m n ++ uhOHGates m n v ++ [.x (uhVWire m n)] ++
          (List.ofFn gateLists).flatten ++ uhDiffusionGates m n =
        ((uhDiffusionGates m n ++ uhOHGates m n v) ++
          ([.x (uhVWire m n)] ++ (List.ofFn gateLists).flatten)) ++
          uhDiffusionGates m n := by
    simp only [List.append_assoc]
  have hlift : ((1 : Matrix Bool Bool ℂ) ⊗ₖ
        ((List.ofFn blocks).reverse.prod * pauliXVal m n)).reindex
      (uhOCEquiv m n) (uhOCEquiv m n) =
      liftOC ((List.ofFn blocks).reverse.prod * pauliXVal m n) := rfl
  rw [hlist, hlift]
  simp only [Matrix.mul_assoc]
  exact CleanRealizes.mul
    (CleanRealizes.mul
      (CleanRealizes.mul (uhDiffusionGates_cleanRealizes m n) (uhOHGates_cleanRealizes m n v))
      (ocGateCircuit_list_cleanRealizes m n blocks gateLists hblocks))
    (uhDiffusionGates_cleanRealizes m n)

/-- **Clean-Ancilla Complete-Circuit Compilation**:
`completeCircuitTwoCNOTGates m n terms v` is a unitary syntactic gate list over
$\{H, X, T, T^\dagger, \mathrm{CNOT}, CR_y\}$ that cleanly realizes
`uhCompleteCircuitTwoCNOT m n terms v` while uncomputing all `m + 1` scratch ancillas to `0`. -/
theorem completeCircuitTwoCNOTGates_cleanRealizes {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) :
    gateListMatrix (completeCircuitTwoCNOTGates m n terms v) ∈
        Matrix.unitaryGroup (Fin (uhTotalWires m n) → Bool) ℂ ∧
      CleanRealizes m n (uhCompleteCircuitTwoCNOT m n terms v)
        (completeCircuitTwoCNOTGates m n terms v) := by
  rw [completeCircuitTwoCNOTGates, uhCompleteCircuitTwoCNOT_def, ocGateCircuitTwoCNOT_def]
  exact completeCircuit_cleanRealizes_aux m n v _ _ fun k ↦
    uBlockTwoCNOTGates_cleanRealizes m n (natToBits m k.1) (terms k).1 (terms k).2

/-- **Clean-Ancilla Literal-Circuit Compilation (`circuit.tex:592`)**:
`completeCircuitTwoCNOTLiteralGates m n terms v` cleanly realizes
`uhCompleteCircuitTwoCNOTLiteral m n terms v` while uncomputing all `m + 1` scratch ancillas. -/
theorem completeCircuitTwoCNOTLiteralGates_cleanRealizes {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) :
    gateListMatrix (completeCircuitTwoCNOTLiteralGates m n terms v) ∈
        Matrix.unitaryGroup (Fin (uhTotalWires m n) → Bool) ℂ ∧
      CleanRealizes m n (uhCompleteCircuitTwoCNOTLiteral m n terms v)
        (completeCircuitTwoCNOTLiteralGates m n terms v) := by
  rw [completeCircuitTwoCNOTLiteralGates, uhCompleteCircuitTwoCNOTLiteral,
    ocGateCircuitTwoCNOTLiteral]
  exact completeCircuit_cleanRealizes_aux m n v _ _ fun k ↦
    uBlockTwoCNOTLiteralGates_cleanRealizes m n (natToBits m k.1) (terms k).1 (terms k).2

/-! ### 4. Syntactic gate-count theorems matching Section 4.4 (`circuit.tex:592`) -/

private lemma uBlockOffDiagTwoCNOTLiteralGates_counts (m n : ℕ) (ℓ₀ : Fin m → Bool)
    (p q : Fin n) :
    twoQubitCount (uBlockOffDiagTwoCNOTLiteralGates m n ℓ₀ p q) = 12 * m + 22 ∧
      cnotCount (uBlockOffDiagTwoCNOTLiteralGates m n ℓ₀ p q) = 12 * m + 22 ∧
      mcryCount (uBlockOffDiagTwoCNOTLiteralGates m n ℓ₀ p q) = 0 ∧
      tGateCount (uBlockOffDiagTwoCNOTLiteralGates m n ℓ₀ p q) = 14 * m + 21 := by
  have hlen1 : ((uhVWire m n, true) :: (uhJWire m n p, false) :: (uhJWire m n q, true) ::
      selCtrls m n ℓ₀).length = m + 3 := by simp
  have h1 := mcxGates_counts (uhTotalWires m n)
    ((uhVWire m n, true) :: (uhJWire m n p, false) :: (uhJWire m n q, true) :: selCtrls m n ℓ₀)
    (uhAWire m n) (scratchList m n)
    (by rw [hlen1]; omega) (by rw [hlen1, scratchList_length]; omega)
  rw [hlen1, show 2 * (m + 3) - 3 = 2 * m + 3 by omega] at h1
  rcases h1 with ⟨h1_2, h1_c, h1_m, h1_t⟩
  simp only [uBlockOffDiagTwoCNOTLiteralGates, uOffGate1Gates, uOffTwoCNOTGates, uOffGate3Gates,
    uOffGate4LiteralGates, twoQubitCount_append, cnotCount_append, mcryCount_append,
    tGateCount_append, twoQubitCount_cons, cnotCount_cons, mcryCount_cons, tGateCount_cons,
    twoQubitCount_nil, cnotCount_nil, mcryCount_nil, tGateCount_nil, h1_2, h1_c, h1_m, h1_t]
  exact ⟨by ring, by ring, by simp, by ring⟩

private lemma uBlockDiagGates_counts_le (m n : ℕ) (ℓ₀ : Fin m → Bool) (p : Fin n) :
    twoQubitCount (uBlockDiagGates m n ℓ₀ p) ≤ 12 * m + 22 ∧
      cnotCount (uBlockDiagGates m n ℓ₀ p) ≤ 12 * m + 22 ∧
      mcryCount (uBlockDiagGates m n ℓ₀ p) = 0 ∧
      tGateCount (uBlockDiagGates m n ℓ₀ p) ≤ 14 * m + 21 := by
  by_cases hm : m = 0
  · subst hm
    have hsub := mcxGates_one_counts (uhTotalWires 0 n) (uhJWire 0 n p, true)
      (uhVWire 0 n) (scratchList 0 n)
    have hnil : selCtrls 0 n ℓ₀ = [] := by simp [selCtrls, List.ofFn_zero]
    rw [uBlockDiagGates, hnil]
    omega
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hlen : ((uhJWire (m' + 1) n p, true) :: selCtrls (m' + 1) n ℓ₀).length =
        m' + 1 + 1 := by simp
    have hmc := mcxGates_counts (uhTotalWires (m' + 1) n)
      ((uhJWire (m' + 1) n p, true) :: selCtrls (m' + 1) n ℓ₀) (uhVWire (m' + 1) n)
      (scratchList (m' + 1) n)
      (by rw [hlen]; omega) (by rw [hlen, scratchList_length]; omega)
    rw [hlen, show 2 * (m' + 1 + 1) - 3 = 2 * m' + 1 by omega] at hmc
    rcases hmc with ⟨hmc_2, hmc_c, hmc_m, hmc_t⟩
    have h6 : 6 * (2 * m' + 1) = 12 * m' + 6 := by ring
    have h7 : 7 * (2 * m' + 1) = 14 * m' + 7 := by ring
    rw [h6] at hmc_2 hmc_c; rw [h7] at hmc_t
    rw [uBlockDiagGates, hmc_2, hmc_c, hmc_m, hmc_t]
    exact ⟨by omega, by omega, rfl, by omega⟩

private lemma uBlockOffDiagTwoCNOTGates_zero_counts (n : ℕ) (ℓ₀ : Fin 0 → Bool) (p q : Fin n) :
    twoQubitCount (uBlockOffDiagTwoCNOTGates 0 n ℓ₀ p q) = 22 ∧
      cnotCount (uBlockOffDiagTwoCNOTGates 0 n ℓ₀ p q) = 22 ∧
      mcryCount (uBlockOffDiagTwoCNOTGates 0 n ℓ₀ p q) = 0 ∧
      tGateCount (uBlockOffDiagTwoCNOTGates 0 n ℓ₀ p q) = 21 := by
  have hlen1 : ((uhVWire 0 n, true) :: (uhJWire 0 n p, false) :: (uhJWire 0 n q, true) ::
      selCtrls 0 n ℓ₀).length = 3 := by simp
  have h1 := mcxGates_counts (uhTotalWires 0 n)
    ((uhVWire 0 n, true) :: (uhJWire 0 n p, false) :: (uhJWire 0 n q, true) :: selCtrls 0 n ℓ₀)
    (uhAWire 0 n) (scratchList 0 n)
    (by rw [hlen1]; omega) (by rw [hlen1, scratchList_length])
  have hnil : selCtrls 0 n ℓ₀ = [] := by simp [selCtrls, List.ofFn_zero]
  rw [hlen1, show 2 * 3 - 3 = 3 by rfl, hnil] at h1
  have h4 := mcxGates_one_counts (uhTotalWires 0 n) (uhVWire 0 n, false)
    (uhAWire 0 n) (scratchList 0 n)
  rcases h1 with ⟨h1_2, h1_c, h1_m, h1_t⟩
  rcases h4 with ⟨h4_2, h4_c, h4_m, h4_t⟩
  simp only [uBlockOffDiagTwoCNOTGates, uOffGate1Gates, uOffTwoCNOTGates, uOffGate3Gates,
    uOffGate4Gates, hnil, twoQubitCount_append, cnotCount_append, mcryCount_append,
    tGateCount_append, twoQubitCount_cons, cnotCount_cons, mcryCount_cons, tGateCount_cons,
    twoQubitCount_nil, cnotCount_nil, mcryCount_nil, tGateCount_nil, h1_2, h1_c, h1_m, h1_t,
    h4_2, h4_c, h4_m, h4_t]
  exact ⟨by norm_num, by norm_num, by simp, by norm_num⟩

private lemma uBlockOffDiagTwoCNOTGates_counts {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (ℓ₀ : Fin m → Bool) (p q : Fin n) :
    twoQubitCount (uBlockOffDiagTwoCNOTGates m n ℓ₀ p q) = 24 * m + 15 ∧
      cnotCount (uBlockOffDiagTwoCNOTGates m n ℓ₀ p q) = 24 * m + 15 ∧
      mcryCount (uBlockOffDiagTwoCNOTGates m n ℓ₀ p q) = 0 ∧
      tGateCount (uBlockOffDiagTwoCNOTGates m n ℓ₀ p q) = 28 * m + 14 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hlen1 : ((uhVWire (m' + 1) n, true) :: (uhJWire (m' + 1) n p, false) ::
      (uhJWire (m' + 1) n q, true) :: selCtrls (m' + 1) n ℓ₀).length = m' + 1 + 3 := by simp
  have h1 := mcxGates_counts (uhTotalWires (m' + 1) n)
    ((uhVWire (m' + 1) n, true) :: (uhJWire (m' + 1) n p, false) ::
      (uhJWire (m' + 1) n q, true) :: selCtrls (m' + 1) n ℓ₀)
    (uhAWire (m' + 1) n) (scratchList (m' + 1) n)
    (by rw [hlen1]; omega) (by rw [hlen1, scratchList_length]; omega)
  rw [hlen1, show 2 * (m' + 1 + 3) - 3 = 2 * m' + 5 by omega] at h1
  have hlen4 : ((uhVWire (m' + 1) n, false) :: selCtrls (m' + 1) n ℓ₀).length =
      m' + 1 + 1 := by simp
  have h4 := mcxGates_counts (uhTotalWires (m' + 1) n)
    ((uhVWire (m' + 1) n, false) :: selCtrls (m' + 1) n ℓ₀)
    (uhAWire (m' + 1) n) (scratchList (m' + 1) n)
    (by rw [hlen4]; omega) (by rw [hlen4, scratchList_length]; omega)
  rw [hlen4, show 2 * (m' + 1 + 1) - 3 = 2 * m' + 1 by omega] at h4
  rcases h1 with ⟨h1_2, h1_c, h1_m, h1_t⟩
  rcases h4 with ⟨h4_2, h4_c, h4_m, h4_t⟩
  simp only [uBlockOffDiagTwoCNOTGates, uOffGate1Gates, uOffTwoCNOTGates, uOffGate3Gates,
    uOffGate4Gates, twoQubitCount_append, cnotCount_append, mcryCount_append, tGateCount_append,
    twoQubitCount_cons, cnotCount_cons, mcryCount_cons, tGateCount_cons, twoQubitCount_nil,
    cnotCount_nil, mcryCount_nil, tGateCount_nil, h1_2, h1_c, h1_m, h1_t, h4_2, h4_c, h4_m, h4_t]
  exact ⟨by rw [Nat.succ_eq_add_one]; ring, by rw [Nat.succ_eq_add_one]; ring, by simp,
    by rw [Nat.succ_eq_add_one]; ring⟩

private lemma uBlockDiagGates_counts_le_repaired {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (ℓ₀ : Fin m → Bool) (p : Fin n) :
    twoQubitCount (uBlockDiagGates m n ℓ₀ p) ≤ 24 * m + 15 ∧
      cnotCount (uBlockDiagGates m n ℓ₀ p) ≤ 24 * m + 15 ∧
      mcryCount (uBlockDiagGates m n ℓ₀ p) = 0 ∧
      tGateCount (uBlockDiagGates m n ℓ₀ p) ≤ 28 * m + 14 := by
  have h := uBlockDiagGates_counts_le m n ℓ₀ p
  omega

private lemma list_sum_map_const {α : Type*} (xs : List α) (c : ℕ) :
    (xs.map fun _ ↦ c).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
    omega

private lemma list_sum_map_le {α : Type*} (xs : List α) (f : α → ℕ) (c : ℕ)
    (hf : ∀ a ∈ xs, f a ≤ c) :
    (xs.map f).sum ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := hf x (by simp)
    have htl := ih fun a ha ↦ hf a (List.mem_cons_of_mem x ha)
    omega

private lemma complete_counts_eq_aux {L m n : ℕ} (v : Fin L → ℝ)
    (blk : Fin L → List (ElemGate (uhTotalWires m n))) (c2 ct : ℕ)
    (hblk : ∀ k : Fin L,
      twoQubitCount (blk k) = c2 ∧ cnotCount (blk k) = c2 ∧
      mcryCount (blk k) = 0 ∧ tGateCount (blk k) = ct) :
    let gs := uhDiffusionGates m n ++ uhOHGates m n v ++ [.x (uhVWire m n)] ++
      (List.ofFn blk).flatten ++ uhDiffusionGates m n
    twoQubitCount gs = L * c2 + L ∧
      cnotCount gs = L * c2 ∧
      mcryCount gs = L ∧
      tGateCount gs = L * ct := by
  have hd := uhDiffusionGates_counts m n
  have ho := uhOHGates_counts m n v
  have hx : twoQubitCount [.x (uhVWire m n)] = 0 ∧ cnotCount [.x (uhVWire m n)] = 0 ∧
      mcryCount [.x (uhVWire m n)] = 0 ∧ tGateCount [.x (uhVWire m n)] = 0 := by
    simp [twoQubitCount_cons, cnotCount_cons, mcryCount_cons, tGateCount_cons,
      twoQubitCount_nil, cnotCount_nil, mcryCount_nil, tGateCount_nil]
  have hmap : ∀ (cnt : List (ElemGate (uhTotalWires m n)) → ℕ) (c : ℕ),
      (∀ k : Fin L, cnt (blk k) = c) →
      ((List.ofFn blk).map cnt).sum = L * c := by
    intro cnt c hcnt
    have hcongr : (List.ofFn blk).map cnt = (List.ofFn blk).map fun _ ↦ c := by
      refine List.map_congr_left fun g hg ↦ ?_
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hg
      exact hcnt k
    rw [hcongr, list_sum_map_const, List.length_ofFn]
  simp only [twoQubitCount_append, cnotCount_append, mcryCount_append, tGateCount_append,
    twoQubitCount_flatten, cnotCount_flatten, mcryCount_flatten, tGateCount_flatten, hd, ho, hx,
    hmap twoQubitCount c2 (fun k ↦ (hblk k).1),
    hmap cnotCount c2 (fun k ↦ (hblk k).2.1),
    hmap mcryCount 0 (fun k ↦ (hblk k).2.2.1),
    hmap tGateCount ct (fun k ↦ (hblk k).2.2.2)]
  refine ⟨by omega, by omega, by omega, by omega⟩

private lemma complete_counts_le_aux {L m n : ℕ} (v : Fin L → ℝ)
    (blk : Fin L → List (ElemGate (uhTotalWires m n))) (c2 ct : ℕ)
    (hblk : ∀ k : Fin L,
      twoQubitCount (blk k) ≤ c2 ∧ cnotCount (blk k) ≤ c2 ∧
      mcryCount (blk k) = 0 ∧ tGateCount (blk k) ≤ ct) :
    let gs := uhDiffusionGates m n ++ uhOHGates m n v ++ [.x (uhVWire m n)] ++
      (List.ofFn blk).flatten ++ uhDiffusionGates m n
    twoQubitCount gs ≤ L * c2 + L ∧
      cnotCount gs ≤ L * c2 ∧
      mcryCount gs = L ∧
      tGateCount gs ≤ L * ct := by
  have hd := uhDiffusionGates_counts m n
  have ho := uhOHGates_counts m n v
  have hx : twoQubitCount [.x (uhVWire m n)] = 0 ∧ cnotCount [.x (uhVWire m n)] = 0 ∧
      mcryCount [.x (uhVWire m n)] = 0 ∧ tGateCount [.x (uhVWire m n)] = 0 := by
    simp [twoQubitCount_cons, cnotCount_cons, mcryCount_cons, tGateCount_cons,
      twoQubitCount_nil, cnotCount_nil, mcryCount_nil, tGateCount_nil]
  have h2 : ((List.ofFn blk).map twoQubitCount).sum ≤ L * c2 := by
    have hr := list_sum_map_le (List.ofFn blk) twoQubitCount c2 fun g hg ↦ by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hg; exact (hblk k).1
    rwa [List.length_ofFn] at hr
  have hc : ((List.ofFn blk).map cnotCount).sum ≤ L * c2 := by
    have hr := list_sum_map_le (List.ofFn blk) cnotCount c2 fun g hg ↦ by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hg; exact (hblk k).2.1
    rwa [List.length_ofFn] at hr
  have hmc : ((List.ofFn blk).map mcryCount).sum = 0 := by
    have hcongr : (List.ofFn blk).map mcryCount = (List.ofFn blk).map fun _ ↦ 0 := by
      refine List.map_congr_left fun g hg ↦ ?_
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hg; exact (hblk k).2.2.1
    rw [hcongr, list_sum_map_const, Nat.mul_zero]
  have ht : ((List.ofFn blk).map tGateCount).sum ≤ L * ct := by
    have hr := list_sum_map_le (List.ofFn blk) tGateCount ct fun g hg ↦ by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hg; exact (hblk k).2.2.2
    rwa [List.length_ofFn] at hr
  simp only [twoQubitCount_append, cnotCount_append, mcryCount_append, tGateCount_append,
    twoQubitCount_flatten, cnotCount_flatten, mcryCount_flatten, tGateCount_flatten, hd, ho, hx,
    hmc]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **Exact Literal Figure 6 Syntactic Gate Counts (`circuit.tex:592`)**:
for any off-diagonal term tuple `terms : Fin L → Fin n × Fin n` (`(terms k).1 ≠ (terms k).2`),
the compiled gate list `completeCircuitTwoCNOTLiteralGates m n terms v` uses **exactly**
`12 * L * m + 23 * L` two-qubit gates (`12 * L * m + 22 * L` CNOTs and `L` controlled-$R_y$
gates) and **exactly** `14 * L * m + 21 * L` $T$-gates. -/
theorem completeCircuitTwoCNOTLiteralGates_counts_of_offDiag {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (hoff : ∀ k : Fin L, (terms k).1 ≠ (terms k).2)
    (v : Fin L → ℝ) :
    twoQubitCount (completeCircuitTwoCNOTLiteralGates m n terms v) = 12 * L * m + 23 * L ∧
      cnotCount (completeCircuitTwoCNOTLiteralGates m n terms v) = 12 * L * m + 22 * L ∧
      mcryCount (completeCircuitTwoCNOTLiteralGates m n terms v) = L ∧
      tGateCount (completeCircuitTwoCNOTLiteralGates m n terms v) = 14 * L * m + 21 * L := by
  have h := complete_counts_eq_aux v
    (fun k ↦ uBlockTwoCNOTLiteralGates m n (natToBits m k.1) (terms k).1 (terms k).2)
    (12 * m + 22) (14 * m + 21) fun k ↦ by
      simp only [uBlockTwoCNOTLiteralGates, hoff k, ↓reduceIte]
      exact uBlockOffDiagTwoCNOTLiteralGates_counts m n _ _ _
  refine ⟨?_, ?_, h.2.2.1, ?_⟩ <;> dsimp only at h
  · rw [completeCircuitTwoCNOTLiteralGates, h.1]; ring
  · rw [completeCircuitTwoCNOTLiteralGates, h.2.1]; ring
  · rw [completeCircuitTwoCNOTLiteralGates, h.2.2.2]; ring

/-- **General Literal Figure 6 Syntactic Gate-Count Bound (`circuit.tex:592`)**:
for any term tuple `terms : Fin L → Fin n × Fin n` (allowing diagonal `p = q` terms),
`completeCircuitTwoCNOTLiteralGates m n terms v` satisfies the paper's `12 * L * m + 23 * L`
two-qubit and `14 * L * m + 21 * L` $T$-gate upper bounds. -/
theorem completeCircuitTwoCNOTLiteralGates_counts_le {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) :
    twoQubitCount (completeCircuitTwoCNOTLiteralGates m n terms v) ≤ 12 * L * m + 23 * L ∧
      cnotCount (completeCircuitTwoCNOTLiteralGates m n terms v) ≤ 12 * L * m + 22 * L ∧
      mcryCount (completeCircuitTwoCNOTLiteralGates m n terms v) = L ∧
      tGateCount (completeCircuitTwoCNOTLiteralGates m n terms v) ≤ 14 * L * m + 21 * L := by
  have h := complete_counts_le_aux v
    (fun k ↦ uBlockTwoCNOTLiteralGates m n (natToBits m k.1) (terms k).1 (terms k).2)
    (12 * m + 22) (14 * m + 21) fun k ↦ by
      by_cases hpq : (terms k).1 = (terms k).2
      · simp only [uBlockTwoCNOTLiteralGates, hpq, ↓reduceIte]
        exact uBlockDiagGates_counts_le m n _ _
      · simp only [uBlockTwoCNOTLiteralGates, hpq, ↓reduceIte]
        have hc := uBlockOffDiagTwoCNOTLiteralGates_counts m n (natToBits m k.1)
          (terms k).1 (terms k).2
        exact ⟨hc.1.le, hc.2.1.le, hc.2.2.1, hc.2.2.2.le⟩
  refine ⟨?_, ?_, h.2.2.1, ?_⟩ <;> dsimp only at h
  · exact h.1.trans_eq (by ring)
  · exact h.2.1.trans_eq (by ring)
  · exact h.2.2.2.trans_eq (by ring)

/-- **Exact Repaired Slice-4 Syntactic Gate Counts (`m = 0`)**:
when `m = 0` and all `L` terms are off-diagonal, `completeCircuitTwoCNOTGates 0 n terms v` uses
`23 * L` two-qubit gates (`22 * L` CNOTs + `L` controlled-$R_y$s) and `21 * L` $T$-gates. -/
theorem completeCircuitTwoCNOTGates_zero_counts_of_offDiag {L : ℕ} (n : ℕ)
    (terms : Fin L → Fin n × Fin n) (hoff : ∀ k : Fin L, (terms k).1 ≠ (terms k).2)
    (v : Fin L → ℝ) :
    twoQubitCount (completeCircuitTwoCNOTGates 0 n terms v) = 23 * L ∧
      cnotCount (completeCircuitTwoCNOTGates 0 n terms v) = 22 * L ∧
      mcryCount (completeCircuitTwoCNOTGates 0 n terms v) = L ∧
      tGateCount (completeCircuitTwoCNOTGates 0 n terms v) = 21 * L := by
  have h := complete_counts_eq_aux v
    (fun k ↦ uBlockTwoCNOTGates 0 n (natToBits 0 k.1) (terms k).1 (terms k).2) 22 21 fun k ↦ by
      simp only [uBlockTwoCNOTGates, hoff k, ↓reduceIte]
      exact uBlockOffDiagTwoCNOTGates_zero_counts n _ _ _
  refine ⟨?_, ?_, h.2.2.1, ?_⟩ <;> dsimp only at h
  · rw [completeCircuitTwoCNOTGates, h.1]; ring
  · rw [completeCircuitTwoCNOTGates, h.2.1]; ring
  · rw [completeCircuitTwoCNOTGates, h.2.2.2]; ring

/-- **Exact Repaired Slice-4 Syntactic Gate Counts (`1 ≤ m`)**:
with selection control $C_\ell$ restored on Slice 4 (`uhCompleteCircuitTwoCNOT`), when `1 ≤ m`
and all `L` terms are off-diagonal, `completeCircuitTwoCNOTGates m n terms v` uses **exactly**
`24 * L * m + 16 * L` two-qubit gates (`24 * L * m + 15 * L` CNOTs and `L` controlled-$R_y$
gates) and **exactly** `28 * L * m + 14 * L` $T$-gates. -/
theorem completeCircuitTwoCNOTGates_counts_of_offDiag {L m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (terms : Fin L → Fin n × Fin n) (hoff : ∀ k : Fin L, (terms k).1 ≠ (terms k).2)
    (v : Fin L → ℝ) :
    twoQubitCount (completeCircuitTwoCNOTGates m n terms v) = 24 * L * m + 16 * L ∧
      cnotCount (completeCircuitTwoCNOTGates m n terms v) = 24 * L * m + 15 * L ∧
      mcryCount (completeCircuitTwoCNOTGates m n terms v) = L ∧
      tGateCount (completeCircuitTwoCNOTGates m n terms v) = 28 * L * m + 14 * L := by
  have h := complete_counts_eq_aux v
    (fun k ↦ uBlockTwoCNOTGates m n (natToBits m k.1) (terms k).1 (terms k).2)
    (24 * m + 15) (28 * m + 14) fun k ↦ by
      simp only [uBlockTwoCNOTGates, hoff k, ↓reduceIte]
      exact uBlockOffDiagTwoCNOTGates_counts hm n _ _ _
  refine ⟨?_, ?_, h.2.2.1, ?_⟩ <;> dsimp only at h
  · rw [completeCircuitTwoCNOTGates, h.1]; ring
  · rw [completeCircuitTwoCNOTGates, h.2.1]; ring
  · rw [completeCircuitTwoCNOTGates, h.2.2.2]; ring

/-- **General Repaired Slice-4 Syntactic Gate-Count Bounds**:
for any `m, n, L : ℕ` and arbitrary `terms : Fin L → Fin n × Fin n` (including diagonal terms),
the compiled gate list `completeCircuitTwoCNOTGates m n terms v` satisfies the repaired upper
bounds (`23 * L` two-qubit / `21 * L` $T$-gates at `m = 0`; `24 * L * m + 16 * L` two-qubit /
`28 * L * m + 14 * L` $T$-gates for `1 ≤ m`). -/
theorem completeCircuitTwoCNOTGates_counts_le {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) :
    (m = 0 →
      twoQubitCount (completeCircuitTwoCNOTGates 0 n terms v) ≤ 23 * L ∧
      cnotCount (completeCircuitTwoCNOTGates 0 n terms v) ≤ 22 * L ∧
      mcryCount (completeCircuitTwoCNOTGates 0 n terms v) = L ∧
      tGateCount (completeCircuitTwoCNOTGates 0 n terms v) ≤ 21 * L) ∧
    (1 ≤ m →
      twoQubitCount (completeCircuitTwoCNOTGates m n terms v) ≤ 24 * L * m + 16 * L ∧
      cnotCount (completeCircuitTwoCNOTGates m n terms v) ≤ 24 * L * m + 15 * L ∧
      mcryCount (completeCircuitTwoCNOTGates m n terms v) = L ∧
      tGateCount (completeCircuitTwoCNOTGates m n terms v) ≤ 28 * L * m + 14 * L) := by
  constructor
  · intro hm0
    subst hm0
    have h := complete_counts_le_aux v
      (fun k ↦ uBlockTwoCNOTGates 0 n (natToBits 0 k.1) (terms k).1 (terms k).2)
      22 21 fun k ↦ by
        by_cases hpq : (terms k).1 = (terms k).2
        · simp only [uBlockTwoCNOTGates, hpq, ↓reduceIte]
          exact uBlockDiagGates_counts_le 0 n _ _
        · simp only [uBlockTwoCNOTGates, hpq, ↓reduceIte]
          have hc := uBlockOffDiagTwoCNOTGates_zero_counts n (natToBits 0 k.1)
            (terms k).1 (terms k).2
          exact ⟨hc.1.le, hc.2.1.le, hc.2.2.1, hc.2.2.2.le⟩
    refine ⟨?_, ?_, h.2.2.1, ?_⟩ <;> dsimp only at h
    · exact h.1.trans_eq (by ring)
    · exact h.2.1.trans_eq (by ring)
    · exact h.2.2.2.trans_eq (by ring)
  · intro hm1
    have h := complete_counts_le_aux v
      (fun k ↦ uBlockTwoCNOTGates m n (natToBits m k.1) (terms k).1 (terms k).2)
      (24 * m + 15) (28 * m + 14) fun k ↦ by
        by_cases hpq : (terms k).1 = (terms k).2
        · simp only [uBlockTwoCNOTGates, hpq, ↓reduceIte]
          exact uBlockDiagGates_counts_le_repaired hm1 n _ _
        · simp only [uBlockTwoCNOTGates, hpq, ↓reduceIte]
          have hc := uBlockOffDiagTwoCNOTGates_counts hm1 n (natToBits m k.1)
            (terms k).1 (terms k).2
          exact ⟨hc.1.le, hc.2.1.le, hc.2.2.1, hc.2.2.2.le⟩
    refine ⟨?_, ?_, h.2.2.1, ?_⟩ <;> dsimp only at h
    · exact h.1.trans_eq (by ring)
    · exact h.2.1.trans_eq (by ring)
    · exact h.2.2.2.trans_eq (by ring)

end Papers.arxiv_2402_11205
