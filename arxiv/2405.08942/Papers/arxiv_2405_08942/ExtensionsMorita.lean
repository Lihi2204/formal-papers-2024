module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugce Pekacar Calci, Serhat Emirhan Soycan,
   "Reversibility of rings with respect to the Zhou Radical", arXiv:2405.08942,
   https://arxiv.org/abs/2405.08942v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_08942/README.md.
-/

public import PaperLib.RingTheory.Morita.Context.Defs
public import PaperLib.RingTheory.Noetherian.FormalTriangular
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2405_08942.IdealsProductsCorners

/-!
# Power Series, Morita Contexts, Triangular Rings, and Generalized Matrix Rings

This module formalizes Section 3 (excluding the $H_{(s,t)}(R)$ and $L_{(s,t)}(R)$ subrings) of
Tugce Pekacar Calci and Serhat Emirhan Soycan, *"Reversibility of rings with respect to the Zhou
Radical"* (`arXiv:2405.08942v1`):

1. **Lemma 3.1 (`\label{polinomial}`, `main.tex:489-491`) and Proposition 3.2
   (`main.tex:493-499`)**: $\delta(R\llbracket x \rrbracket) \subseteq \delta(R) +
   \langle x \rangle$ (`constantCoeff_mem_zhouRadical_of_mem_zhouRadical`,
   `zhouRadical_powerSeries_le`), and if $R\llbracket x \rrbracket$ is $\delta$-reversible then $R$
   is $\delta$-reversible (`isDeltaReversible_of_powerSeries`).
2. **Lemma 3.3 (`\label{Morita}`, `main.tex:518-560`) and Theorem 3.4 (`main.tex:564-574`)**:
   for a trivial Morita context `C`, `r ∈ δ(C.MatrixRing) → r.tl ∈ δ(A) ∧ r.br ∈ δ(B)`
   (`mem_zhouRadical_trivialMorita_tl_and_br`), and for any Morita context `C`,
   $\delta$-reversibility of `C.MatrixRing` implies $\delta$-reversibility of both `A` and `B`
   (`isDeltaReversible_of_moritaMatrixRing`).
3. **Özcan–Gürgün Lemma 5.1 (`main.tex:582-586`) and Corollary 3.5 (`\label{moritacont}`,
   `main.tex:589-597`)**: diagonal radical containment and $\delta$-reversibility descent for
   formal triangular matrix rings `FormalTriangular S T M`
   (`mem_zhouRadical_formalTriangular_fst_and_snd`, `isDeltaReversible_of_formalTriangular`).
4. **Corollary 3.6 (`\label{tnr}`, `main.tex:599-601`), Introduction converse counterexample
   (`main.tex:67-68`), and Remark 3.7 (`main.tex:603-605`)**:
   - If $T_n(R)$ ($n \ge 1$) is $\delta$-reversible then $R$ is $\delta$-reversible
     (`isDeltaReversible_of_upperTriangular`).
   - Counterexample to the converse claimed in the Introduction (`main.tex:67-68`):
     $M_2(\mathbb{Z}/2\mathbb{Z})$ is $\delta$-reversible while
     $T_2(M_2(\mathbb{Z}/2\mathbb{Z}))$ is not
     (`not_isDeltaReversible_upperTriangular_fin_two_matrix_zmod_two`).
   - Remark 3.7: for every $n \ge 2$, $\mathbb{Z}$ is $\delta$-reversible whereas $M_n(\mathbb{Z})$
     is not (`exists_isDeltaReversible_not_isDeltaReversible_matrix_fin_n`).
5. **Generalized matrix rings $K_s(R)$ (`main.tex:657-660`), Lemma 3.12 (`\label{K0R}`,
   `main.tex:662-674`), and Theorem 3.13 (`main.tex:676-682`)**:
   - Construction of `generalizedMatrixPairing`, `GeneralizedMatrixRing`, and `K0Ring` via
     `Algebra.MoritaPairing`.
   - Exact radical formula $\delta(K_0(R)) = J(K_0(R)) = \{x \mid x.\mathrm{tl}, x.\mathrm{br} \in
     J(R)\}$ (`mem_jacobson_K0_iff`, `zhouRadical_K0_eq_jacobson`, `mem_zhouRadical_K0_iff`).
   - Disproof of literal Lemma 3.12 over $\mathbb{Z}/2\mathbb{Z}$ (`not_lemma_3_12_zmod_two`).
   - Sharp repair of Theorem 3.13: $K_0(R)$ is $\delta$-reversible if and only if $R$ is
     $J$-reversible (`isDeltaReversible_K0_iff`), together with the sound reverse implication
     (`isDeltaReversible_of_K0`) and disproof of the forward implication over
     $M_2(\mathbb{Z}/2\mathbb{Z})$ (`not_thm_3_13_matrix_fin_two_zmod_two`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_08942

open MulOpposite

/-! ### 1. Power Series Rings (Lemma 3.1 and Proposition 3.2) -/

section PowerSeries

variable {R : Type*} [Ring R]

/-- Lemma 3.1 (`\label{polinomial}`, `main.tex:489-491`, coefficient form): the constant
coefficient of any power series in $\delta(R\llbracket x \rrbracket)$ lies in $\delta(R)$. -/
theorem constantCoeff_mem_zhouRadical_of_mem_zhouRadical {f : PowerSeries R}
    (hf : f ∈ zhouRadical (PowerSeries R)) :
    PowerSeries.constantCoeff f ∈ zhouRadical R :=
  mem_zhouRadical_of_surjective PowerSeries.constantCoeff
    (fun r ↦ ⟨PowerSeries.C r, PowerSeries.constantCoeff_C r⟩) hf

private theorem powerSeries_eq_C_constantCoeff_add_mul_X (f : PowerSeries R) :
    f = PowerSeries.C (PowerSeries.constantCoeff f) +
      PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1) f) * PowerSeries.X := by
  ext n
  cases n with
  | zero =>
    rw [map_add, PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp
  | succ k =>
    rw [map_add, PowerSeries.coeff_succ_C, zero_add, PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (k, 1)]
    · simp [PowerSeries.coeff_mk]
    · intro p hp hpne
      simp only [Finset.mem_antidiagonal] at hp
      have hp2 : p.2 ≠ 1 := by
        intro h1
        apply hpne
        exact Prod.ext (by omega) h1
      simp [PowerSeries.coeff_X, hp2]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : k + 1 = k + 1)) hmem

/-- Lemma 3.1 (`\label{polinomial}`, `main.tex:489-491`, Özcan–Gürgün Proposition 3.15):
$\delta(R\llbracket x \rrbracket) \subseteq \delta(R) + \langle x \rangle$. -/
theorem zhouRadical_powerSeries_le :
    zhouRadical (PowerSeries R) ≤
      (zhouRadical R).map PowerSeries.C ⊔ Ideal.span ({PowerSeries.X} : Set (PowerSeries R)) := by
  intro f hf
  rw [powerSeries_eq_C_constantCoeff_add_mul_X f]
  refine Submodule.add_mem_sup ?_ ?_
  · exact Ideal.mem_map_of_mem PowerSeries.C
      (constantCoeff_mem_zhouRadical_of_mem_zhouRadical hf)
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton PowerSeries.X))

/-- Proposition 3.2 (`main.tex:493-499`): if $R\llbracket x \rrbracket$ is $\delta$-reversible,
then $R$ is $\delta$-reversible. -/
theorem isDeltaReversible_of_powerSeries (h : IsDeltaReversible (PowerSeries R)) :
    IsDeltaReversible R :=
  isDeltaReversible_of_retract PowerSeries.constantCoeff
    (fun r ↦ ⟨PowerSeries.C r, PowerSeries.constantCoeff_C r⟩)
    PowerSeries.C (map_zero _) (map_mul _) PowerSeries.constantCoeff_C h

end PowerSeries

/-! ### 2. Morita Contexts (Lemma 3.3 and Theorem 3.4) -/

section MoritaContext

variable {K A B M N : Type*} [CommRing K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
  [AddCommGroup M] [Module K M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
  [AddCommGroup N] [Module K N] [Module B N] [Module Aᵐᵒᵖ N] [SMulCommClass B Aᵐᵒᵖ N]

/-- Lemma 3.3 (`\label{Morita}`, `main.tex:518-560`): in a trivial Morita context
(`C.fstPairing = 0`, `C.sndPairing = 0`), every element $r \in \delta(\Lambda(C))$ has diagonal
entries $r.\mathrm{tl} \in \delta(A)$ and $r.\mathrm{br} \in \delta(B)$. -/
theorem mem_zhouRadical_trivialMorita_tl_and_br (C : Algebra.MoritaPairing K A B M N)
    (hfst : C.fstPairing = 0) (hsnd : C.sndPairing = 0) {r : C.MatrixRing}
    (hr : r ∈ zhouRadical C.MatrixRing) :
    r.tl ∈ zhouRadical A ∧ r.br ∈ zhouRadical B := by
  let π₁ : C.MatrixRing →+* A :=
    { toFun := Algebra.MoritaPairing.MatrixRing.tl
      map_one' := rfl
      map_mul' := fun x y ↦ by simp [hfst]
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let π₂ : C.MatrixRing →+* B :=
    { toFun := Algebra.MoritaPairing.MatrixRing.br
      map_one' := rfl
      map_mul' := fun x y ↦ by simp [hsnd]
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine ⟨mem_zhouRadical_of_surjective π₁ (fun a ↦ ⟨⟨a, 0, 0, 0⟩, rfl⟩) hr,
    mem_zhouRadical_of_surjective π₂ (fun b ↦ ⟨⟨0, 0, 0, b⟩, rfl⟩) hr⟩

/-- Theorem 3.4 (`main.tex:564-574`, general Morita contexts, specializing in particular to trivial
Morita contexts): if `C.MatrixRing` is $\delta$-reversible, then both `A` and `B` are
$\delta$-reversible (proved via the diagonal corners $e_1 \Lambda(C) e_1 \cong A$ and
$e_2 \Lambda(C) e_2 \cong B$). -/
theorem isDeltaReversible_of_moritaMatrixRing
    [IsScalarTower K A M] [IsScalarTower K Bᵐᵒᵖ M]
    [IsScalarTower K B N] [IsScalarTower K Aᵐᵒᵖ N]
    (C : Algebra.MoritaPairing K A B M N)
    (hC : IsDeltaReversible C.MatrixRing) :
    IsDeltaReversible A ∧ IsDeltaReversible B :=
  ⟨(isDeltaReversible_equiv_iff C.diagFstCornerAlgEquiv.toRingEquiv).mp
      (isDeltaReversible_corner_of_isDeltaReversible hC C.isIdempotentElem_diagFst),
    (isDeltaReversible_equiv_iff C.diagSndCornerAlgEquiv.toRingEquiv).mp
      (isDeltaReversible_corner_of_isDeltaReversible hC C.isIdempotentElem_diagSnd)⟩

end MoritaContext

/-! ### 3. Formal Triangular Matrix Rings (Özcan–Gürgün Lemma 5.1 and Corollary 3.5) -/

section FormalTriangular

variable {S T M : Type*} [Ring S] [Ring T] [AddCommGroup M]
  [Module S M] [Module Tᵐᵒᵖ M] [SMulCommClass S Tᵐᵒᵖ M]

/-- Özcan–Gürgün Lemma 5.1 (`main.tex:582-586`): every element of the Zhou radical of a formal
triangular matrix ring $\begin{bmatrix} S & M \\ 0 & T \end{bmatrix}$ has diagonal entries in
$\delta(S)$ and $\delta(T)$. -/
theorem mem_zhouRadical_formalTriangular_fst_and_snd {x : FormalTriangular S T M}
    (hx : x ∈ zhouRadical (FormalTriangular S T M)) :
    x.fst ∈ zhouRadical S ∧ x.snd ∈ zhouRadical T :=
  ⟨mem_zhouRadical_of_surjective (FormalTriangular.fstHom S T M)
      FormalTriangular.fstHom_surjective hx,
    mem_zhouRadical_of_surjective (FormalTriangular.sndHom S T M)
      FormalTriangular.sndHom_surjective hx⟩

/-- Corollary 3.5 (`\label{moritacont}`, `main.tex:589-597`): if the formal triangular matrix ring
$\begin{bmatrix} S & M \\ 0 & T \end{bmatrix}$ is $\delta$-reversible, then both $S$ and $T$ are
$\delta$-reversible. -/
theorem isDeltaReversible_of_formalTriangular
    (h : IsDeltaReversible (FormalTriangular S T M)) :
    IsDeltaReversible S ∧ IsDeltaReversible T :=
  ⟨isDeltaReversible_of_retract (FormalTriangular.fstHom S T M)
      FormalTriangular.fstHom_surjective (fun s ↦ ⟨s, 0, 0⟩) rfl
      (fun _ _ ↦ by ext <;> simp) (fun _ ↦ rfl) h,
    isDeltaReversible_of_retract (FormalTriangular.sndHom S T M)
      FormalTriangular.sndHom_surjective (fun t ↦ ⟨0, 0, t⟩) rfl
      (fun _ _ ↦ by ext <;> simp) (fun _ ↦ rfl) h⟩

end FormalTriangular

/-! ### 4. Upper Triangular and Full Matrix Rings (Cor. 3.6, Intro Counterexample, Rem. 3.7) -/

section UpperTriangularAndMatrix

/-- Corollary 3.6 (`\label{tnr}`, `main.tex:599-601`): for every $n \ge 1$, if $T_n(R)$ is
$\delta$-reversible, then $R$ is $\delta$-reversible. -/
theorem isDeltaReversible_of_upperTriangular {R : Type*} [Ring R] {n : ℕ} [NeZero n]
    (h : IsDeltaReversible (Matrix.upperTriangularSubring (Fin n) R)) :
    IsDeltaReversible R := by
  let π : Matrix.upperTriangularSubring (Fin n) R →+* R :=
    { toFun := fun X ↦ X.1 0 0
      map_one' := by simp
      map_mul' := fun X Y ↦
        Matrix.mul_apply_diag_of_isUpperTriangular
          (Matrix.mem_upperTriangularSubring.mp X.2)
          (Matrix.mem_upperTriangularSubring.mp Y.2) 0
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let ι : R → Matrix.upperTriangularSubring (Fin n) R := fun r ↦
    ⟨Matrix.diagonal (fun _ : Fin n ↦ r),
      Matrix.diagonalSubring_le_upperTriangularSubring (Matrix.diagonal_mem_diagonalSubring _)⟩
  have hπι : ∀ r : R, π (ι r) = r := fun r ↦ by
    change Matrix.diagonal (fun _ : Fin n ↦ r) 0 0 = r
    simp
  exact isDeltaReversible_of_retract π (fun r ↦ ⟨ι r, hπι r⟩) ι
    (Subtype.ext (by ext i j; by_cases hij : i = j <;> simp [ι, hij]))
    (fun a b ↦ Subtype.ext (by ext i j; by_cases hij : i = j <;> simp [ι, hij])) hπι h

/-- Disproof of the converse of Corollary 3.6 claimed in the Introduction (`main.tex:67-68`):
$M_2(\mathbb{Z}/2\mathbb{Z})$ is $\delta$-reversible (being semisimple), whereas the upper
triangular matrix ring $T_2(M_2(\mathbb{Z}/2\mathbb{Z}))$ is not $\delta$-reversible. -/
theorem not_isDeltaReversible_upperTriangular_fin_two_matrix_zmod_two :
    IsDeltaReversible (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      ¬ IsDeltaReversible
        (Matrix.upperTriangularSubring (Fin 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  let M := Matrix (Fin 2) (Fin 2) (ZMod 2)
  let T := Matrix.upperTriangularSubring (Fin 2) M
  refine ⟨not_isDeltaReversible_pi_nat_matrix_fin_two_zmod_two.1 0, fun hT ↦ ?_⟩
  let a₀ : M := Matrix.single (1 : Fin 2) 1 (1 : ZMod 2)
  let b₀ : M := Matrix.single (0 : Fin 2) 1 (1 : ZMod 2)
  let A : T := ⟨Matrix.single (0 : Fin 2) 0 a₀,
    Matrix.single_mem_upperTriangularSubring (by decide) a₀⟩
  let B : T := ⟨Matrix.single (0 : Fin 2) 0 b₀,
    Matrix.single_mem_upperTriangularSubring (by decide) b₀⟩
  have ha₀b₀ : a₀ * b₀ = 0 := by decide
  have hb₀a₀ : b₀ * a₀ = b₀ := by decide
  have hAB : A * B = 0 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, ha₀b₀]
  have hBA00 : (B * A).1 0 0 = b₀ := by
    simp [A, B, hb₀a₀]
  let K : Submodule Tᵐᵒᵖ T :=
    { carrier := {X : T | X.1 0 0 0 0 = 0 ∧ X.1 0 0 0 1 = 0}
      add_mem' := fun {X Y} hX hY ↦
        ⟨by change X.1 0 0 0 0 + Y.1 0 0 0 0 = 0; rw [hX.1, hY.1, add_zero],
          by change X.1 0 0 0 1 + Y.1 0 0 0 1 = 0; rw [hX.2, hY.2, add_zero]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun r X hX ↦ by
        have hmul : (X * unop r).1 0 0 = X.1 0 0 * (unop r).1 0 0 :=
          Matrix.mul_apply_diag_of_isUpperTriangular
            (Matrix.mem_upperTriangularSubring.mp X.2)
            (Matrix.mem_upperTriangularSubring.mp (unop r).2) (0 : Fin 2)
        refine ⟨?_, ?_⟩
        · change (X * unop r).1 0 0 0 0 = 0
          rw [hmul, Matrix.mul_apply, Fin.sum_univ_two, hX.1, hX.2]
          simp
        · change (X * unop r).1 0 0 0 1 = 0
          rw [hmul, Matrix.mul_apply, Fin.sum_univ_two, hX.1, hX.2]
          simp }
  have hBA_not_K : B * A ∉ K := by
    intro hmem
    have h1 : (B * A).1 0 0 0 1 = 0 := hmem.2
    rw [hBA00] at h1
    exact (by decide : b₀ 0 1 ≠ 0) h1
  have hK_coatom : IsCoatom K := by
    refine ⟨fun htop ↦ hBA_not_K (by rw [htop]; trivial), fun L hKL ↦ ?_⟩
    rw [Submodule.eq_top_iff']
    have hnot : ¬ L ≤ K := not_le_of_gt hKL
    rw [IsConcreteLE.not_le_iff_exists] at hnot
    rcases hnot with ⟨X, hXL, hXK⟩
    have hex : ∃ j₀ : Fin 2, X.1 0 0 0 j₀ = 1 := by
      by_contra hall
      push Not at hall
      apply hXK
      refine ⟨?_, ?_⟩
      · have h0 := hall 0
        generalize X.1 0 0 0 0 = u at h0 ⊢
        fin_cases u
        · rfl
        · exact absurd rfl h0
      · have h1 := hall 1
        generalize X.1 0 0 0 1 = u at h1 ⊢
        fin_cases u
        · rfl
        · exact absurd rfl h1
    rcases hex with ⟨j₀, hj₀⟩
    let D : T := ⟨Matrix.single (0 : Fin 2) 0 (Matrix.single j₀ (0 : Fin 2) (1 : ZMod 2)),
      Matrix.single_mem_upperTriangularSubring (by decide) _⟩
    have hXD_L : X * D ∈ L := L.smul_mem (op D) hXL
    have h1XD_K : 1 - X * D ∈ K := by
      have hmul : (X * D).1 0 0 = X.1 0 0 * Matrix.single j₀ (0 : Fin 2) (1 : ZMod 2) := by
        simp [D]
      have h100 : (1 : T).1 0 0 0 0 = 1 := by decide
      have h101 : (1 : T).1 0 0 0 1 = 0 := by decide
      refine ⟨?_, ?_⟩
      · change (1 : T).1 0 0 0 0 - (X * D).1 0 0 0 0 = 0
        rw [h100, hmul, Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases j₀ <;> (dsimp at hj₀; simp [hj₀])
      · change (1 : T).1 0 0 0 1 - (X * D).1 0 0 0 1 = 0
        rw [h101, hmul, Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases j₀ <;> simp
    have h1_L : (1 : T) ∈ L := by
      have hsum : (1 - X * D) + X * D = 1 := sub_add_cancel 1 (X * D)
      exact hsum ▸ L.add_mem (hKL.le h1XD_K) hXD_L
    intro Y
    simpa using L.smul_mem (op Y) h1_L
  have hK_ess : TauCeti.IsEssential K := by
    rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro X hX0
    by_cases hXK : X ∈ K
    · exact ⟨op (1 : T), by simpa using hXK, by simpa using hX0⟩
    · have hX00_ne : X.1 0 0 ≠ 0 := by
        intro h0
        apply hXK
        exact ⟨by rw [h0]; rfl, by rw [h0]; rfl⟩
      let E01 : T := ⟨Matrix.single (0 : Fin 2) 1 (1 : M),
        Matrix.single_mem_upperTriangularSubring (by decide) 1⟩
      refine ⟨op E01, ?_, ?_⟩
      · change X * E01 ∈ K
        have hmul : (X * E01).1 0 0 = 0 := by
          simp [E01]
        exact ⟨by rw [hmul]; rfl, by rw [hmul]; rfl⟩
      · intro h0
        have h01 : (X * E01).1 0 1 = 0 := by
          have h0' : X * E01 = 0 := h0
          rw [h0']; rfl
        have hcalc : (X * E01).1 0 1 = X.1 0 0 := by
          simp [E01, Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        exact hX00_ne (hcalc.symm.trans h01)
  have hBA_rad : B * A ∈ zhouRadical T := isDeltaReversible_iff.mp hT hAB
  exact hBA_not_K (mem_zhouRadical_iff_forall_isCoatom_isEssential.mp hBA_rad K hK_coatom hK_ess)

/-- Remark 3.7 (`main.tex:603-605`): for every $n \ge 2$, $\mathbb{Z}$ is $\delta$-reversible
whereas the full matrix ring $M_n(\mathbb{Z})$ is not $\delta$-reversible. -/
theorem exists_isDeltaReversible_not_isDeltaReversible_matrix_fin_n {n : ℕ} (hn : 2 ≤ n) :
    IsDeltaReversible ℤ ∧ ¬ IsDeltaReversible (Matrix (Fin n) (Fin n) ℤ) := by
  refine ⟨isDeltaReversible_of_commRing, fun hM ↦ ?_⟩
  let R := Matrix (Fin n) (Fin n) ℤ
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let A : R := Matrix.single i1 i1 (1 : ℤ)
  let B : R := Matrix.single i0 i1 (1 : ℤ)
  have hAB : A * B = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : i1 = i ∧ i1 = k
    · rcases h1 with ⟨rfl, rfl⟩
      have hne : ¬ (i0 = i1 ∧ i1 = j) := fun h ↦ hi01 h.1
      simp [B, Matrix.single_apply_of_ne _ _ _ _ _ hne]
    · simp [A, Matrix.single_apply_of_ne _ _ _ _ _ h1]
  have hBA : B * A = B := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i1]
    · by_cases hi : i0 = i
      · by_cases hj : i1 = j
        · subst hi; subst hj; simp [A, B]
        · simp [A, B, Matrix.single_apply_of_ne _ _ _ _ _ (fun h ↦ hj h.2)]
      · simp [A, B, Matrix.single_apply_of_ne _ _ _ _ _ (fun h ↦ hi h.1)]
    · intro k _ hki1
      have hne : ¬ (i1 = k ∧ i1 = j) := fun h ↦ hki1 h.1.symm
      simp [A, Matrix.single_apply_of_ne _ _ _ _ _ hne]
    · intro hmem
      exact absurd (Finset.mem_univ i1) hmem
  let K : Submodule Rᵐᵒᵖ R :=
    { carrier := {X : R | ∀ j : Fin n, (2 : ℤ) ∣ X i0 j}
      add_mem' := fun {X Y} hX hY j ↦ dvd_add (hX j) (hY j)
      zero_mem' := fun _ ↦ dvd_zero 2
      smul_mem' := fun r X hX j ↦ by
        change (2 : ℤ) ∣ (X * unop r) i0 j
        rw [Matrix.mul_apply]
        exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left (hX k) _ }
  have hB_not_K : B ∉ K := by
    intro hBK
    have hdvd : (2 : ℤ) ∣ B i0 i1 := hBK i1
    have h1 : B i0 i1 = 1 := by simp [B]
    rw [h1] at hdvd
    omega
  have hK_coatom : IsCoatom K := by
    refine ⟨fun htop ↦ hB_not_K (by rw [htop]; trivial), fun L hKL ↦ ?_⟩
    rw [Submodule.eq_top_iff']
    have hnot : ¬ L ≤ K := not_le_of_gt hKL
    rw [IsConcreteLE.not_le_iff_exists] at hnot
    rcases hnot with ⟨X, hXL, hXK⟩
    have hex : ∃ j₀ : Fin n, ¬ (2 : ℤ) ∣ X i0 j₀ := by
      by_contra hall
      push Not at hall
      exact hXK hall
    rcases hex with ⟨j₀, hj₀⟩
    have hdvd_sub : (2 : ℤ) ∣ X i0 j₀ - 1 := by
      rcases Int.emod_two_eq_zero_or_one (X i0 j₀) with h0 | h1
      · exact absurd (Int.dvd_of_emod_eq_zero h0) hj₀
      · exact Int.dvd_of_emod_eq_zero (by omega)
    intro Y
    let Z : R := ∑ j : Fin n, X * Matrix.single j₀ j (Y i0 j)
    have hZ_L : Z ∈ L := L.sum_mem fun j _ ↦ L.smul_mem (op (Matrix.single j₀ j (Y i0 j))) hXL
    have hZ_entry : ∀ j : Fin n, Z i0 j = X i0 j₀ * Y i0 j := fun j ↦ by
      have hsum : Z i0 j = ∑ j' : Fin n, (X * Matrix.single j₀ j' (Y i0 j')) i0 j :=
        Matrix.sum_apply i0 j Finset.univ (fun j' ↦ X * Matrix.single j₀ j' (Y i0 j'))
      rw [hsum, Finset.sum_eq_single j]
      · rw [Matrix.mul_apply, Finset.sum_eq_single j₀]
        · simp
        · intro k _ hkj₀
          have hne : ¬ (j₀ = k ∧ j = j) := fun h ↦ hkj₀ h.1.symm
          simp [Matrix.single_apply_of_ne _ _ _ _ _ hne]
        · intro hmem
          exact absurd (Finset.mem_univ j₀) hmem
      · intro j' _ hj'j
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : ¬ (j₀ = k ∧ j' = j) := fun h ↦ hj'j h.2
        simp [Matrix.single_apply_of_ne _ _ _ _ _ hne]
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
    have hZY_K : Z - Y ∈ K := fun j ↦ by
      change (2 : ℤ) ∣ Z i0 j - Y i0 j
      rw [hZ_entry j]
      have hfac : X i0 j₀ * Y i0 j - Y i0 j = (X i0 j₀ - 1) * Y i0 j := by ring
      rw [hfac]
      exact dvd_mul_of_dvd_left hdvd_sub _
    have hsum : Z - (Z - Y) = Y := sub_sub_cancel Z Y
    exact hsum ▸ L.sub_mem hZ_L (hKL.le hZY_K)
  have hK_ess : TauCeti.IsEssential K := by
    rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro X hX0
    let two : R := Matrix.diagonal (fun _ : Fin n ↦ (2 : ℤ))
    refine ⟨op two, ?_, ?_⟩
    · intro j
      change (2 : ℤ) ∣ (X * two) i0 j
      rw [Matrix.mul_diagonal]
      exact dvd_mul_left 2 (X i0 j)
    · intro h0
      apply hX0
      ext i j
      have hij : (X * two) i j = 0 := by
        have h0' : X * two = 0 := h0
        rw [h0', Matrix.zero_apply]
      rw [Matrix.mul_diagonal] at hij
      rw [Matrix.zero_apply]
      omega
  have hBA_rad : B * A ∈ zhouRadical R := isDeltaReversible_iff.mp hM hAB
  rw [hBA] at hBA_rad
  exact hB_not_K (mem_zhouRadical_iff_forall_isCoatom_isEssential.mp hBA_rad K hK_coatom hK_ess)

end UpperTriangularAndMatrix

/-! ### 5. Generalized Matrix Rings $K_s(R)$ (Lemma 3.12 and Theorem 3.13) -/

section GeneralizedMatrixRing

variable {R : Type*} [Ring R]

/-- The $\mathbb{Z}$-linear Morita pairing on `(R, R, R, R)` with central multiplier `s ∈ Z(R)`,
defining the generalized matrix ring $K_s(R)$ (`main.tex:657-660`). -/
def generalizedMatrixPairing (s : R) (hs : s ∈ Subring.center R) :
    Algebra.MoritaPairing ℤ R R R R where
  fstPairing :=
    { toFun := fun x ↦
        { toFun := fun y ↦ s * (x * y)
          map_add' := fun y₁ y₂ ↦ by rw [mul_add, mul_add]
          map_smul' := fun k y ↦ by rw [mul_smul_comm, mul_smul_comm]; rfl }
      map_add' := fun x₁ x₂ ↦ by ext y; simp [add_mul, mul_add]
      map_smul' := fun k x ↦ by
        ext y
        change s * ((k • x) * y) = k • (s * (x * y))
        rw [smul_mul_assoc, mul_smul_comm] }
  sndPairing :=
    { toFun := fun y ↦
        { toFun := fun x ↦ s * (y * x)
          map_add' := fun x₁ x₂ ↦ by rw [mul_add, mul_add]
          map_smul' := fun k x ↦ by rw [mul_smul_comm, mul_smul_comm]; rfl }
      map_add' := fun y₁ y₂ ↦ by ext x; simp [add_mul, mul_add]
      map_smul' := fun k y ↦ by
        ext x
        change s * ((k • y) * x) = k • (s * (y * x))
        rw [smul_mul_assoc, mul_smul_comm] }
  fstPairing_smul_left a p q := by
    change s * ((a * p) * q) = a * (s * (p * q))
    rw [← mul_assoc, ← mul_assoc, ← Subring.mem_center_iff.mp hs a, mul_assoc, mul_assoc]
  fstPairing_smul_right a p q := by
    change s * (p * (q * a)) = s * (p * q) * a
    simp only [mul_assoc]
  fstPairing_balance b p q := by
    change s * ((p * b) * q) = s * (p * (b * q))
    simp only [mul_assoc]
  sndPairing_smul_left b q p := by
    change s * ((b * q) * p) = b * (s * (q * p))
    rw [← mul_assoc, ← mul_assoc, ← Subring.mem_center_iff.mp hs b, mul_assoc, mul_assoc]
  sndPairing_smul_right b q p := by
    change s * (q * (p * b)) = s * (q * p) * b
    simp only [mul_assoc]
  sndPairing_balance a q p := by
    change s * ((q * a) * p) = s * (q * (a * p))
    simp only [mul_assoc]
  fstPairing_smul_eq_sndPairing p p' q := by
    change (s * (p * q)) * p' = p * (s * (q * p'))
    rw [← mul_assoc, ← mul_assoc, ← Subring.mem_center_iff.mp hs p]
    simp only [mul_assoc]
  sndPairing_smul_eq_fstPairing q q' p := by
    change (s * (q * p)) * q' = q * (s * (p * q'))
    rw [← mul_assoc, ← mul_assoc, ← Subring.mem_center_iff.mp hs q]
    simp only [mul_assoc]

/-- Evaluation of the first pairing of `generalizedMatrixPairing`. -/
@[simp]
theorem generalizedMatrixPairing_fstPairing_apply (s : R) (hs : s ∈ Subring.center R) (x y : R) :
    (generalizedMatrixPairing s hs).fstPairing x y = s * (x * y) := by
  rfl

/-- Evaluation of the second pairing of `generalizedMatrixPairing`. -/
@[simp]
theorem generalizedMatrixPairing_sndPairing_apply (s : R) (hs : s ∈ Subring.center R) (y x : R) :
    (generalizedMatrixPairing s hs).sndPairing y x = s * (y * x) := by
  rfl

variable (R) in
/-- The generalized matrix ring $K_s(R)$ (`main.tex:657-660`) realized as the Morita matrix ring
of `generalizedMatrixPairing s hs`. -/
abbrev GeneralizedMatrixRing (s : R) (hs : s ∈ Subring.center R) :=
  (generalizedMatrixPairing s hs).MatrixRing

variable (R) in
/-- The trivial generalized matrix ring $K_0(R)$ (`main.tex:662-682`). -/
abbrev K0Ring :=
  GeneralizedMatrixRing R 0 (Subring.zero_mem _)

variable (R) in
private def k0SwapEquiv : K0Ring R ≃+* K0Ring R where
  toFun x := ⟨x.br, x.bl, x.tr, x.tl⟩
  invFun y := ⟨y.br, y.bl, y.tr, y.tl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    ext <;> simp [add_comm]
  map_add' _ _ := rfl

private theorem mem_jacobson_of_surjective {S T : Type*} [Ring S] [Ring T] (π : S →+* T)
    (hπ : Function.Surjective π) {x : S} (hx : x ∈ Ring.jacobson S) :
    π x ∈ Ring.jacobson T := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right] at hx ⊢
  intro t
  obtain ⟨s, rfl⟩ := hπ t
  have hu := (hx s).map π
  simpa using hu

/-- Exact characterization of the Jacobson radical of $K_0(R)$:
$x \in J(K_0(R)) \iff x.\mathrm{tl} \in J(R) \land x.\mathrm{br} \in J(R)$. -/
theorem mem_jacobson_K0_iff {x : K0Ring R} :
    x ∈ Ring.jacobson (K0Ring R) ↔ x.tl ∈ Ring.jacobson R ∧ x.br ∈ Ring.jacobson R := by
  constructor
  · intro hx
    let π₁ : K0Ring R →+* R :=
      { toFun := Algebra.MoritaPairing.MatrixRing.tl
        map_one' := rfl
        map_mul' := fun a b ↦ by simp
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    let π₂ : K0Ring R →+* R :=
      { toFun := Algebra.MoritaPairing.MatrixRing.br
        map_one' := rfl
        map_mul' := fun a b ↦ by simp
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    exact ⟨mem_jacobson_of_surjective π₁ (fun a ↦ ⟨⟨a, 0, 0, 0⟩, rfl⟩) hx,
      mem_jacobson_of_surjective π₂ (fun b ↦ ⟨⟨0, 0, 0, b⟩, rfl⟩) hx⟩
  · rintro ⟨htl, hbr⟩
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right] at htl hbr ⊢
    intro y
    obtain ⟨u, hu⟩ := htl y.tl
    obtain ⟨v, hv⟩ := hbr y.br
    let z : K0Ring R := 1 + x * y
    have hztl : z.tl = (u : R) := by
      change 1 + (x.tl * y.tl + 0 * (x.tr * y.bl)) = (u : R)
      rw [zero_mul, add_zero, hu]
    have hzbr : z.br = (v : R) := by
      change 1 + (0 * (x.bl * y.tr) + x.br * y.br) = (v : R)
      rw [zero_mul, zero_add, hv]
    let w : K0Ring R :=
      ⟨(↑u⁻¹ : R), -(↑u⁻¹ : R) * z.tr * (↑v⁻¹ : R), -(↑v⁻¹ : R) * z.bl * (↑u⁻¹ : R), (↑v⁻¹ : R)⟩
    refine ⟨⟨z, w, ?_, ?_⟩, rfl⟩
    · ext
      · simp [w, hztl]
      · simp only [Algebra.MoritaPairing.MatrixRing.mul_tr, Algebra.MoritaPairing.MatrixRing.one_tr,
          w, hztl, smul_eq_mul, op_smul_eq_mul]
        calc (u : R) * (-(↑u⁻¹ : R) * z.tr * (↑v⁻¹ : R)) + z.tr * (↑v⁻¹ : R)
            = -(((u : R) * (↑u⁻¹ : R)) * z.tr * (↑v⁻¹ : R)) + z.tr * (↑v⁻¹ : R) := by noncomm_ring
          _ = -(z.tr * (↑v⁻¹ : R)) + z.tr * (↑v⁻¹ : R) := by rw [Units.mul_inv, one_mul]
          _ = 0 := neg_add_cancel _
      · simp only [Algebra.MoritaPairing.MatrixRing.mul_bl, Algebra.MoritaPairing.MatrixRing.one_bl,
          w, hzbr, smul_eq_mul, op_smul_eq_mul]
        calc z.bl * (↑u⁻¹ : R) + (v : R) * (-(↑v⁻¹ : R) * z.bl * (↑u⁻¹ : R))
            = z.bl * (↑u⁻¹ : R) - (((v : R) * (↑v⁻¹ : R)) * z.bl * (↑u⁻¹ : R)) := by noncomm_ring
          _ = z.bl * (↑u⁻¹ : R) - z.bl * (↑u⁻¹ : R) := by rw [Units.mul_inv, one_mul]
          _ = 0 := sub_self _
      · simp [w, hzbr]
    · ext
      · simp [w, hztl]
      · simp only [Algebra.MoritaPairing.MatrixRing.mul_tr, Algebra.MoritaPairing.MatrixRing.one_tr,
          w, hzbr, smul_eq_mul, op_smul_eq_mul]
        calc (↑u⁻¹ : R) * z.tr + -(↑u⁻¹ : R) * z.tr * (↑v⁻¹ : R) * (v : R)
            = (↑u⁻¹ : R) * z.tr - (↑u⁻¹ : R) * z.tr * ((↑v⁻¹ : R) * (v : R)) := by noncomm_ring
          _ = (↑u⁻¹ : R) * z.tr - (↑u⁻¹ : R) * z.tr := by rw [Units.inv_mul, mul_one]
          _ = 0 := sub_self _
      · simp only [Algebra.MoritaPairing.MatrixRing.mul_bl, Algebra.MoritaPairing.MatrixRing.one_bl,
          w, hztl, smul_eq_mul, op_smul_eq_mul]
        calc -(↑v⁻¹ : R) * z.bl * (↑u⁻¹ : R) * (u : R) + (↑v⁻¹ : R) * z.bl
            = -((↑v⁻¹ : R) * z.bl * ((↑u⁻¹ : R) * (u : R))) + (↑v⁻¹ : R) * z.bl := by noncomm_ring
          _ = -((↑v⁻¹ : R) * z.bl) + (↑v⁻¹ : R) * z.bl := by rw [Units.inv_mul, mul_one]
          _ = 0 := neg_add_cancel _
      · simp [w, hzbr]

private theorem tl_mem_jacobson_of_mem_zhouRadical_K0 {x : K0Ring R}
    (hx : x ∈ zhouRadical (K0Ring R)) :
    x.tl ∈ Ring.jacobson R := by
  rw [Ring.mem_jacobson_iff_forall_isCoatom_rightIdeal]
  intro N hN
  let M : Submodule (K0Ring R)ᵐᵒᵖ (K0Ring R) :=
    { carrier := {y : K0Ring R | y.tl ∈ N}
      add_mem' := fun {y z} hy hz ↦ N.add_mem hy hz
      zero_mem' := N.zero_mem
      smul_mem' := fun r y hy ↦ by
        change (y * unop r).tl ∈ N
        have hmul : (y * unop r).tl = op (unop r).tl • y.tl := by simp
        rw [hmul]
        exact N.smul_mem _ hy }
  have hM_coatom : IsCoatom M := by
    refine ⟨fun htop ↦ hN.1 ?_, fun L hML ↦ ?_⟩
    · rw [Submodule.eq_top_iff']
      intro a
      have ha : (⟨a, 0, 0, 0⟩ : K0Ring R) ∈ M := by rw [htop]; trivial
      exact ha
    · rw [Submodule.eq_top_iff']
      have hnot : ¬ L ≤ M := not_le_of_gt hML
      rw [IsConcreteLE.not_le_iff_exists] at hnot
      rcases hnot with ⟨y, hyL, hyM⟩
      have hytlN : y.tl ∉ N := hyM
      have hsup : Submodule.span Rᵐᵒᵖ ({y.tl} : Set R) ⊔ N = ⊤ := by
        refine hN.2 _ (lt_of_le_of_ne le_sup_right fun h ↦ hytlN ?_)
        rw [← Submodule.span_singleton_le_iff_mem]
        exact h ▸ le_sup_left
      have h1 : (1 : R) ∈ Submodule.span Rᵐᵒᵖ ({y.tl} : Set R) ⊔ N := by
        rw [hsup]; trivial
      rw [Submodule.mem_sup] at h1
      rcases h1 with ⟨a, ha, n, hnN, han⟩
      rw [Submodule.mem_span_singleton] at ha
      rcases ha with ⟨⟨r⟩, rfl⟩
      change y.tl * r + n = 1 at han
      let e : K0Ring R := ⟨r, 0, 0, 0⟩
      have hye_L : y * e ∈ L := L.smul_mem (op e) hyL
      have h1ye_M : 1 - y * e ∈ M := by
        change 1 - (y * e).tl ∈ N
        have htl_eq : 1 - (y * e).tl = n := by
          have : (y * e).tl = y.tl * r := by simp [e]
          rw [this, ← han, add_sub_cancel_left]
        rwa [htl_eq]
      have h1_L : (1 : K0Ring R) ∈ L := by
        have hsum : (1 - y * e) + y * e = 1 := sub_add_cancel 1 (y * e)
        exact hsum ▸ L.add_mem (hML.le h1ye_M) hye_L
      intro z
      simpa using L.smul_mem (op z) h1_L
  have hM_ess : TauCeti.IsEssential M := by
    rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro y hy0
    by_cases hytl : y.tl = 0
    · exact ⟨op (1 : K0Ring R), by simp [M, hytl], by simpa using hy0⟩
    · let e12 : K0Ring R := ⟨0, 1, 0, 0⟩
      refine ⟨op e12, ?_, ?_⟩
      · change (y * e12).tl ∈ N
        have h0 : (y * e12).tl = 0 := by simp [e12]
        rw [h0]
        exact N.zero_mem
      · intro h0
        have htr : (y * e12).tr = 0 := by
          have h0' : y * e12 = 0 := h0
          rw [h0']; rfl
        have hcalc : (y * e12).tr = y.tl := by simp [e12]
        exact hytl (hcalc.symm.trans htr)
  exact mem_zhouRadical_iff_forall_isCoatom_isEssential.mp hx M hM_coatom hM_ess

/-- Sharp repair of Lemma 3.12 (`\label{K0R}`, `main.tex:662-674`): for every ring $R$,
$\delta(K_0(R)) = J(K_0(R))$. -/
theorem zhouRadical_K0_eq_jacobson :
    zhouRadical (K0Ring R) = Ring.jacobson (K0Ring R) := by
  refine le_antisymm (fun x hx ↦ mem_jacobson_K0_iff.mpr ?_) jacobson_le_zhouRadical
  refine ⟨tl_mem_jacobson_of_mem_zhouRadical_K0 hx, ?_⟩
  have hswap : k0SwapEquiv R x ∈ zhouRadical (K0Ring R) :=
    (mem_zhouRadical_equiv_iff (k0SwapEquiv R)).mpr hx
  exact tl_mem_jacobson_of_mem_zhouRadical_K0 hswap

/-- Sharp repair of Lemma 3.12 (`\label{K0R}`, `main.tex:662-674`, coordinate form):
$x \in \delta(K_0(R)) \iff x.\mathrm{tl} \in J(R) \land x.\mathrm{br} \in J(R)$. -/
theorem mem_zhouRadical_K0_iff {x : K0Ring R} :
    x ∈ zhouRadical (K0Ring R) ↔ x.tl ∈ Ring.jacobson R ∧ x.br ∈ Ring.jacobson R := by
  rw [zhouRadical_K0_eq_jacobson, mem_jacobson_K0_iff]

/-- Disproof of literal Lemma 3.12 (`\label{K0R}`, `main.tex:662-666`): over
$R = \mathbb{Z}/2\mathbb{Z}$, the identity element of $K_0(\mathbb{Z}/2\mathbb{Z})$ has both
diagonal entries in $\delta(\mathbb{Z}/2\mathbb{Z})$, yet does not belong to
$\delta(K_0(\mathbb{Z}/2\mathbb{Z}))$. -/
theorem not_lemma_3_12_zmod_two :
    (1 : K0Ring (ZMod 2)).tl ∈ zhouRadical (ZMod 2) ∧
      (1 : K0Ring (ZMod 2)).br ∈ zhouRadical (ZMod 2) ∧
      (1 : K0Ring (ZMod 2)) ∉ zhouRadical (K0Ring (ZMod 2)) := by
  have h1_rad : (1 : ZMod 2) ∈ zhouRadical (ZMod 2) := by
    rw [mem_zhouRadical_iff_forall_isCoatom_isEssential]
    intro M hM hE
    have hM_bot : M = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      by_contra hz0
      have hz1 : z = 1 := by
        fin_cases z
        · exact absurd rfl hz0
        · rfl
      have hM_top : M = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro y
        have h1M : (1 : ZMod 2) ∈ M := hz1 ▸ hz
        simpa using M.smul_mem (op y) h1M
      exact hM.1 hM_top
    exact absurd (hM_bot ▸ hE) TauCeti.not_isEssential_bot
  refine ⟨h1_rad, h1_rad, fun h1K ↦ ?_⟩
  have h1J : (1 : ZMod 2) ∈ Ring.jacobson (ZMod 2) := (mem_zhouRadical_K0_iff.mp h1K).1
  have hu : IsUnit (1 + (1 : ZMod 2) * (-1)) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp h1J (-1)
  have h0 : (1 : ZMod 2) + 1 * (-1) = 0 := by decide
  rw [h0] at hu
  rcases hu with ⟨u, hu0⟩
  have h10 : (1 : ZMod 2) = 0 := by
    calc (1 : ZMod 2) = (u : ZMod 2) * (↑u⁻¹ : ZMod 2) := (Units.mul_inv u).symm
      _ = 0 * (↑u⁻¹ : ZMod 2) := by rw [hu0]
      _ = 0 := zero_mul _
  exact (by decide : (1 : ZMod 2) ≠ 0) h10

/-- Sharp repair of Theorem 3.13 (`main.tex:676-682`): $K_0(R)$ is $\delta$-reversible if and only
if $R$ is $J$-reversible. -/
theorem isDeltaReversible_K0_iff :
    IsDeltaReversible (K0Ring R) ↔ IsJReversible R := by
  rw [isDeltaReversible_iff, isJReversible_iff]
  constructor
  · intro h a b hab
    let A : K0Ring R := ⟨a, 0, 0, 0⟩
    let B : K0Ring R := ⟨b, 0, 0, 0⟩
    have hAB : A * B = 0 := by
      ext <;> simp [A, B, hab]
    have hBA : B * A ∈ zhouRadical (K0Ring R) := h hAB
    have htl := (mem_zhouRadical_K0_iff.mp hBA).1
    simpa [A, B] using htl
  · intro h A B hAB
    rw [mem_zhouRadical_K0_iff]
    have htl0 : A.tl * B.tl = 0 := by
      have := congrArg Algebra.MoritaPairing.MatrixRing.tl hAB
      simpa using this
    have hbr0 : A.br * B.br = 0 := by
      have := congrArg Algebra.MoritaPairing.MatrixRing.br hAB
      simpa using this
    refine ⟨?_, ?_⟩
    · simpa using h htl0
    · simpa using h hbr0

/-- Sound direction of Theorem 3.13 (`main.tex:676-682`): if $K_0(R)$ is $\delta$-reversible, then
$R$ is $\delta$-reversible. -/
theorem isDeltaReversible_of_K0 (h : IsDeltaReversible (K0Ring R)) :
    IsDeltaReversible R :=
  isDeltaReversible_of_isJReversible (isDeltaReversible_K0_iff.mp h)

/-- Disproof of literal Theorem 3.13 (`main.tex:676-678`): $M_2(\mathbb{Z}/2\mathbb{Z})$ is
$\delta$-reversible, yet $K_0(M_2(\mathbb{Z}/2\mathbb{Z}))$ is not $\delta$-reversible. -/
theorem not_thm_3_13_matrix_fin_two_zmod_two :
    IsDeltaReversible (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      ¬ IsDeltaReversible (K0Ring (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  refine ⟨not_isDeltaReversible_pi_nat_matrix_fin_two_zmod_two.1 0, fun hK ↦ ?_⟩
  have hJ : IsJReversible (Matrix (Fin 2) (Fin 2) (ZMod 2)) := isDeltaReversible_K0_iff.mp hK
  let a₀ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single (1 : Fin 2) 1 (1 : ZMod 2)
  let b₀ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single (0 : Fin 2) 1 (1 : ZMod 2)
  let y₀ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single (1 : Fin 2) 0 (1 : ZMod 2)
  have hab : a₀ * b₀ = 0 := by decide
  have hbaJ : b₀ * a₀ ∈ Ring.jacobson (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    isJReversible_iff.mp hJ hab
  obtain ⟨u, hu⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hbaJ y₀
  have hne : ∀ v : Matrix (Fin 2) (Fin 2) (ZMod 2), (1 + b₀ * a₀ * y₀) * v ≠ 1 := by decide
  exact hne (↑u⁻¹) (by rw [← hu, Units.mul_inv])

end GeneralizedMatrixRing

/-- Unconditional non-degenerate witnesses for Proposition 3.2 ($R\llbracket x \rrbracket$),
Theorem 3.4 (trivial Morita context `MatrixRing`), and Corollary 3.5 (`FormalTriangular`):
`PowerSeries (ZMod 2)`, `C.MatrixRing` for the trivial Morita pairing on `(ZMod 2, ZMod 2, ZMod 2,
ZMod 2)`, and `FormalTriangular (ZMod 2) (ZMod 2) (ZMod 2)` are all $\delta$-reversible. -/
theorem nonvacuity_extensions_morita_triangular :
    IsDeltaReversible (PowerSeries (ZMod 2)) ∧
      IsDeltaReversible (generalizedMatrixPairing (0 : ZMod 2) (Subring.zero_mem _)).MatrixRing ∧
      IsDeltaReversible (FormalTriangular (ZMod 2) (ZMod 2) (ZMod 2)) := by
  have hPS : IsDeltaReversible (PowerSeries (ZMod 2)) := isDeltaReversible_of_commRing
  have hK0 :
      IsDeltaReversible (generalizedMatrixPairing (0 : ZMod 2) (Subring.zero_mem _)).MatrixRing :=
    isDeltaReversible_K0_iff.mpr isJReversible_of_isReversible
  have hFT : IsDeltaReversible (FormalTriangular (ZMod 2) (ZMod 2) (ZMod 2)) := by
    let e : FormalTriangular (ZMod 2) (ZMod 2) (ZMod 2) ≃+*
        Matrix.upperTriangularSubring (Fin 2) (ZMod 2) :=
      { toFun := fun x ↦ ⟨Matrix.of ![![x.fst, x.offDiag], ![0, x.snd]], by
          rw [Matrix.mem_upperTriangularSubring]
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all⟩
        invFun := fun M ↦ ⟨M.1 0 0, M.1 0 1, M.1 1 1⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun M ↦ by
          apply Subtype.ext
          ext i j
          have h10 : M.1 1 0 = 0 :=
            Matrix.mem_upperTriangularSubring.mp M.2 (by decide : (0 : Fin 2) < 1)
          fin_cases i <;> fin_cases j <;> simp [h10]
        map_mul' := fun x y ↦ by
          apply Subtype.ext
          ext i j
          fin_cases i <;> fin_cases j <;> simp
        map_add' := fun x y ↦ by
          apply Subtype.ext
          ext i j
          fin_cases i <;> fin_cases j <;> simp }
    exact (isDeltaReversible_equiv_iff e).mpr
      (isDeltaReversible_of_isJReversible isJReversible_upperTriangular2_commRing)
  exact ⟨hPS, hK0, hFT⟩

end Papers.arxiv_2405_08942
