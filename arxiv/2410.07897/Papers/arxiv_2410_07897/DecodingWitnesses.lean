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

public import Papers.arxiv_2410_07897.ChannelDecoding
public import Papers.arxiv_2410_07897.BCJRWolf
public import Papers.arxiv_2410_07897.MultiGoalShannon
public import Papers.arxiv_2410_07897.DegenerateTrellis
public import Papers.arxiv_2410_07897.CSSTrellis

import Mathlib.Tactic

/-!
# Concrete Joint-Hypothesis Witnesses for QSC Decoding, Twin Merging, and Trellis DP

Provides unconditional, non-degenerate joint-hypothesis witness theorems on concrete carriers
(`fourQubitCode`, `fourQubitCheckMatrix`, `fourQubitJointTOF`, `fourEvenCode`, and a twin-bearing
length-2 repetition code trellis) for:
- `StabilizerCode.exists_unitary_encoder`, `qsc_decode_extract_of_eq_mul_S_unitary_hermitian`,
  and `qsc_decode_effective_extract_eq_smul_of_coset_hermitian` (`qsc_decode_fourQubit_witness`);
- `Trellis.algMerge_isMinimal` (`algMerge_isMinimal_witness`);
- `viterbi_ndml_correct` (`viterbi_ndml_fourQubit_witness`);
- `sumProdDP_eq_sum_codewords` and `sum_cosetMul_channelProb` (`sumProdDP_fourQubit_witness`);
- `dml_sumProdDP_of_isMinimalJoint` (`dml_sumProdDP_fourQubit_witness`);
- `bcjrMultiGoalTrellis_stabilizer_isMinimal` (`bcjrMultiGoalTrellis_stabilizer_fourQubit_witness`);
- `algMerge_extended_presentsJointCode` (`algMerge_extendJointTrellis_fourQubit_witness`);
- `css_trellis_dml_independent_optimality` (`css_trellis_dml_fourEven_witness`).
-/

public section

namespace Papers.arxiv_2410_07897

open QuantumInformation
open scoped Matrix

/-! ### 1. QSC Encoder & Degenerate / Effective-Pauli Recovery Witness (`[[4, 2, 2]]`) -/

private lemma effOfPauli_equiv_eq (c : ZMod 4) (x z : Fin 4 → Bool) :
    effOfPauli (equivPauliQubitGroup 4 (c, x, z)) = fun s ↦ Pauli1.ofBool (x s) (z s) :=
  (congrArg effOfPauli (Subtype.ext (equivPauliQubitGroup_apply (c, x, z)))).trans
    (effOfPauli_pauliNUnitary c x z)

private lemma fourQubitGenX_ne_one : fourQubitGenX ≠ 1 := by
  intro h1
  have heff := congrArg (fun g ↦ effOfPauli g 0) h1
  have hx : effOfPauli fourQubitGenX 0 = Pauli1.X := by
    change effOfPauli (equivPauliQubitGroup 4 (0, fun _ ↦ true, fun _ ↦ false)) 0 = Pauli1.X
    rw [effOfPauli_equiv_eq]
    rfl
  rw [hx, map_one, Pi.one_apply, Pauli1.one_def] at heff
  cases heff

private lemma pauliPhase_one_eq_I : pauliPhase (1 : ZMod 4) = Complex.I := by
  change (Complex.I : ℂ) ^ (1 : ZMod 4).val = Complex.I
  rw [show (1 : ZMod 4).val = 1 by decide]
  exact pow_one Complex.I

private lemma pauliPhase_one_ne_one : pauliPhase (1 : ZMod 4) ≠ 1 := by
  rw [pauliPhase_one_eq_I]
  intro h
  have him := congrArg Complex.im h
  simp at him

private lemma toEuclideanLin_scalar_one_mul {n : ℕ} (E : ↥(pauliQubitGroup n))
    (ψ : QubitSpace n) :
    Matrix.toEuclideanLin
      (equivPauliQubitGroup n (1, fun _ ↦ false, fun _ ↦ false) * E).1.1 ψ =
      pauliPhase (1 : ZMod 4) • Matrix.toEuclideanLin E.1.1 ψ := by
  let Z := equivPauliQubitGroup n (1, fun _ ↦ false, fun _ ↦ false)
  have hZmat : Z.1.1 = pauliPhase (1 : ZMod 4) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    rw [← pauliNMat_zero_false_false (n := n)]
    ext a b
    simp only [Z, equivPauliQubitGroup_apply, coe_pauliNUnitary, Matrix.smul_apply, smul_eq_mul,
      pauliNMat_def, pauliPhase_zero, one_mul]
  have hmul : Matrix.toEuclideanLin (Z.1.1 * E.1.1) =
      Matrix.toEuclideanLin Z.1.1 ∘ₗ Matrix.toEuclideanLin E.1.1 := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul]
  have hone :
      Matrix.toEuclideanLin (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = LinearMap.id := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  rw [Subgroup.coe_mul, Matrix.UnitaryGroup.mul_val, hmul, LinearMap.comp_apply, hZmat,
    LinearEquiv.map_smul Matrix.toEuclideanLin, hone, LinearMap.smul_apply, LinearMap.id_apply]

/-- Unconditional joint-hypothesis witness for `StabilizerCode.exists_unitary_encoder`,
`qsc_decode_extract_of_eq_mul_S_unitary_hermitian`, and
`qsc_decode_effective_extract_eq_smul_of_coset_hermitian` on `fourQubitCode` (`[[4, 2, 2]]`)
with non-identity stabilizer `A = fourQubitGenX`, distinct error `E = Ê * A ≠ Ê`, and
global phase `c = 1 ≠ 0` (`pauliPhase c = Complex.I ≠ 1`) on nonzero logical state
`φ = ket (fun _ ↦ false)`. -/
theorem qsc_decode_fourQubit_witness :
    ∃ (U : Matrix.unitaryGroup (Fin 4 → Bool) ℂ)
      (E E' Ê A : ↥(pauliQubitGroup 4)) (s : Fin 4 → Pauli1) (c : ZMod 4)
      (φ : QubitSpace 2),
      (∀ ψ : QubitSpace 2,
        Matrix.toEuclideanLin U.1 (padZeroState fourQubitCode ψ) ∈ fourQubitCode.codespace) ∧
      Ê.1.1ᴴ = Ê.1.1 ∧
      A ∈ fourQubitCode.S_unitary ∧ A ≠ 1 ∧
      E = Ê * A ∧ E ≠ Ê ∧
      s ∈ fourQubitCode.S_group ∧ effOfPauli E' = effOfPauli Ê * s ∧
      φ ≠ 0 ∧ c = 1 ∧ c ≠ 0 ∧ pauliPhase c = Complex.I ∧ pauliPhase c ≠ 1 ∧
      extractLogicalState fourQubitCode
        (Matrix.toEuclideanLin U.1ᴴ
          (Matrix.toEuclideanLin Ê.1.1
            (Matrix.toEuclideanLin E.1.1
              (Matrix.toEuclideanLin U.1 (padZeroState fourQubitCode φ))))) = φ ∧
      ∀ ψ : QubitSpace 2,
        extractLogicalState fourQubitCode
          (Matrix.toEuclideanLin U.1ᴴ
            (Matrix.toEuclideanLin Ê.1.1
              (Matrix.toEuclideanLin E'.1.1
                (Matrix.toEuclideanLin U.1 (padZeroState fourQubitCode ψ))))) =
          pauliPhase c • ψ := by
  obtain ⟨U, hU⟩ := fourQubitCode.exists_unitary_encoder
  let Ê : ↥(pauliQubitGroup 4) := liftPauli ![.Z, .I, .I, .I]
  let A : ↥(pauliQubitGroup 4) := fourQubitGenX
  let E : ↥(pauliQubitGroup 4) := Ê * A
  let E' : ↥(pauliQubitGroup 4) :=
    equivPauliQubitGroup 4 (1, fun _ ↦ false, fun _ ↦ false) * E
  let s : Fin 4 → Pauli1 := effOfPauli A
  let φ : QubitSpace 2 := ket (fun _ ↦ false)
  have hHerm : Ê.1.1ᴴ = Ê.1.1 := liftPauli_conjTranspose _
  have hA : A ∈ fourQubitCode.S_unitary := Subgroup.subset_closure (by simp [A])
  have hE_ne : E ≠ Ê := mul_ne_left.mpr fourQubitGenX_ne_one
  have hs : s ∈ fourQubitCode.S_group := ⟨A, hA, rfl⟩
  have hcoset : effOfPauli E' = effOfPauli Ê * s := by
    simp only [E', E, s, map_mul, effOfPauli_equiv_eq]
    have h1 : (fun _ : Fin 4 ↦ Pauli1.ofBool false false) = 1 := rfl
    rw [h1, one_mul]
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hval := congrArg (fun v : QubitSpace 2 ↦ v.ofLp (fun _ ↦ false)) h0
    simp [φ, ket_apply] at hval
  have hexact := qsc_decode_extract_of_eq_mul_S_unitary_hermitian fourQubitCode U hU hHerm hA rfl φ
  obtain ⟨c, hc⟩ :=
    qsc_decode_effective_extract_eq_smul_of_coset_hermitian fourQubitCode U hU hHerm hs hcoset
  have hc1 : c = 1 := by
    have hlhs :
        extractLogicalState fourQubitCode
          (Matrix.toEuclideanLin U.1ᴴ
            (Matrix.toEuclideanLin Ê.1.1
              (Matrix.toEuclideanLin E'.1.1
                (Matrix.toEuclideanLin U.1 (padZeroState fourQubitCode φ))))) =
          pauliPhase (1 : ZMod 4) • φ := by
      dsimp only [E']
      rw [toEuclideanLin_scalar_one_mul, map_smul, map_smul, extractLogicalState_smul, hexact]
    have hsmul : pauliPhase c • φ = pauliPhase (1 : ZMod 4) • φ := (hc φ).symm.trans hlhs
    have hphase_eq : pauliPhase c = pauliPhase (1 : ZMod 4) := by
      have hcoord := congrArg (fun v : QubitSpace 2 ↦ v.ofLp (fun _ ↦ false)) hsmul
      simpa [φ, ket_apply] using hcoord
    fin_cases c
    · have him := congrArg Complex.im hphase_eq
      change (pauliPhase 0).im = (pauliPhase (1 : ZMod 4)).im at him
      rw [pauliPhase_one_eq_I, pauliPhase_zero] at him
      simp at him
    · rfl
    · have him := congrArg Complex.im hphase_eq
      rw [pauliPhase_one_eq_I] at him
      change (Complex.I ^ (2 : ZMod 4).val).im = Complex.I.im at him
      rw [show (2 : ZMod 4).val = 2 by decide] at him
      simp [sq] at him
    · have him := congrArg Complex.im hphase_eq
      rw [pauliPhase_one_eq_I] at him
      change (Complex.I ^ (3 : ZMod 4).val).im = Complex.I.im at him
      rw [show (3 : ZMod 4).val = 3 by decide] at him
      simp [pow_succ] at him
      norm_num at him
  refine ⟨U, E, E', Ê, A, s, c, φ, hU, hHerm, hA, fourQubitGenX_ne_one, rfl, hE_ne, hs, hcoset,
    hφ_ne, hc1, ?_, ?_, ?_, hexact, hc⟩
  · rw [hc1]; decide
  · rw [hc1]; exact pauliPhase_one_eq_I
  · rw [hc1]; exact pauliPhase_one_ne_one

/-! ### 2. Twin-Merging (`algMerge`) Minimality Witness on a Non-Biproper Trellis -/

private def repCode2 : Set (Fin 2 → Bool) :=
  {![false, false], ![true, true]}

private lemma mem_repCode2_iff (w : Fin 2 → Bool) : w ∈ repCode2 ↔ w 0 = w 1 := by
  simp only [repCode2, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl) <;> rfl
  · intro h
    cases h0 : w 0 <;> cases h1 : w 1
    · left; ext i; fin_cases i <;> simp_all
    · rw [h0, h1] at h; cases h
    · rw [h0, h1] at h; cases h
    · right; ext i; fin_cases i <;> simp_all

private lemma repCode2_isRectangular : IsRectangular repCode2 := by
  intro t a b c d hac had hbc
  rw [mem_repCode2_iff] at hac had hbc ⊢
  fin_cases t
  · simpa [joinWord_of_ge] using had
  · simp only [joinWord_def] at hac had hbc ⊢
    exact hbc.trans (hac.symm.trans had)
  · simpa [joinWord_of_lt] using hbc

/-- Unconditional joint-hypothesis witness for `Trellis.algMerge_isMinimal` on a reduced
non-biproper simple trellis `T` presenting the nontrivial rectangular binary repetition code
`C = {![false, false], ![true, true]}` of length `2`, exhibiting strict vertex reduction
`T.algMerge.numVertices < T.numVertices` and biproper minimality of `T.algMerge`. -/
theorem algMerge_isMinimal_witness :
    ∃ (C : Set (Fin 2 → Bool)) (T : Trellis.{0, 0} 2 (fun _ ↦ Bool)),
      ![false, false] ∈ C ∧ ![true, true] ∈ C ∧ ![false, true] ∉ C ∧
      IsRectangular C ∧ T.PresentsCode C ∧ T.IsReduced ∧ ¬ T.IsBiproper ∧
      T.algMerge.IsBiproper ∧ T.algMerge.IsMinimal C ∧
      T.algMerge.numVertices < T.numVertices := by
  let twinRepTrellis : Trellis.{0, 0} 2 (fun _ ↦ Bool) :=
    { V := fun t ↦ Fin (if t = 0 then 1 else if t = 1 then 3 else 1)
      fintypeV := fun _ ↦ inferInstance
      decEqV := fun _ ↦ inferInstance
      E := fun t ↦ match t with
        | ⟨0, _⟩ => {((0 : Fin 1), (0 : Fin 3), false), ((0 : Fin 1), (1 : Fin 3), false),
            ((0 : Fin 1), (2 : Fin 3), true)}
        | ⟨1, _⟩ => {((0 : Fin 3), (0 : Fin 1), false), ((1 : Fin 3), (0 : Fin 1), false),
            ((2 : Fin 3), (0 : Fin 1), true)} }
  let minRepTrellis : Trellis.{0, 0} 2 (fun _ ↦ Bool) :=
    { V := fun t ↦ Fin (if t = 0 then 1 else if t = 1 then 2 else 1)
      fintypeV := fun _ ↦ inferInstance
      decEqV := fun _ ↦ inferInstance
      E := fun t ↦ match t with
        | ⟨0, _⟩ => {((0 : Fin 1), (0 : Fin 2), false), ((0 : Fin 1), (1 : Fin 2), true)}
        | ⟨1, _⟩ => {((0 : Fin 2), (0 : Fin 1), false), ((1 : Fin 2), (0 : Fin 1), true)} }
  let twinRepPath0 : twinRepTrellis.Path :=
    { verts := fun t ↦ match t with
        | ⟨0, _⟩ => (0 : Fin 1) | ⟨1, _⟩ => (0 : Fin 3) | ⟨2, _⟩ => (0 : Fin 1)
      word := ![false, false]
      edge_mem := fun t ↦ by fin_cases t <;> simp [twinRepTrellis] }
  let twinRepPath1 : twinRepTrellis.Path :=
    { verts := fun t ↦ match t with
        | ⟨0, _⟩ => (0 : Fin 1) | ⟨1, _⟩ => (1 : Fin 3) | ⟨2, _⟩ => (0 : Fin 1)
      word := ![false, false]
      edge_mem := fun t ↦ by fin_cases t <;> simp [twinRepTrellis] }
  let twinRepPath2 : twinRepTrellis.Path :=
    { verts := fun t ↦ match t with
        | ⟨0, _⟩ => (0 : Fin 1) | ⟨1, _⟩ => (2 : Fin 3) | ⟨2, _⟩ => (0 : Fin 1)
      word := ![true, true]
      edge_mem := fun t ↦ by fin_cases t <;> simp [twinRepTrellis] }
  let minRepPath0 : minRepTrellis.Path :=
    { verts := fun t ↦ match t with
        | ⟨0, _⟩ => (0 : Fin 1) | ⟨1, _⟩ => (0 : Fin 2) | ⟨2, _⟩ => (0 : Fin 1)
      word := ![false, false]
      edge_mem := fun t ↦ by fin_cases t <;> simp [minRepTrellis] }
  let minRepPath1 : minRepTrellis.Path :=
    { verts := fun t ↦ match t with
        | ⟨0, _⟩ => (0 : Fin 1) | ⟨1, _⟩ => (1 : Fin 2) | ⟨2, _⟩ => (0 : Fin 1)
      word := ![true, true]
      edge_mem := fun t ↦ by fin_cases t <;> simp [minRepTrellis] }
  have hP_twin : twinRepTrellis.PresentsCode repCode2 := by
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    ext w
    simp only [Trellis.mem_code_iff, repCode2, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl⟩
      have he0 := p.edge_mem 0
      have he1 := p.edge_mem 1
      change (p.verts 0, p.verts 1, p.word 0) ∈
        ({((0 : Fin 1), (0 : Fin 3), false), ((0 : Fin 1), (1 : Fin 3), false),
          ((0 : Fin 1), (2 : Fin 3), true)} : Finset (Fin 1 × Fin 3 × Bool)) at he0
      change (p.verts 1, p.verts 2, p.word 1) ∈
        ({((0 : Fin 3), (0 : Fin 1), false), ((1 : Fin 3), (0 : Fin 1), false),
          ((2 : Fin 3), (0 : Fin 1), true)} : Finset (Fin 3 × Fin 1 × Bool)) at he1
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0 he1
      rcases he0 with ⟨_, hv1, hw0⟩ | ⟨_, hv1, hw0⟩ | ⟨_, hv1, hw0⟩
      · rcases he1 with ⟨_, _, hw1⟩ | ⟨h01, _⟩ | ⟨h02, _⟩
        · left; ext i; fin_cases i <;> simp_all
        · exact absurd (hv1.symm.trans h01) (by decide)
        · exact absurd (hv1.symm.trans h02) (by decide)
      · rcases he1 with ⟨h10, _⟩ | ⟨_, _, hw1⟩ | ⟨h12, _⟩
        · exact absurd (hv1.symm.trans h10) (by decide)
        · left; ext i; fin_cases i <;> simp_all
        · exact absurd (hv1.symm.trans h12) (by decide)
      · rcases he1 with ⟨h20, _⟩ | ⟨h21, _⟩ | ⟨_, _, hw1⟩
        · exact absurd (hv1.symm.trans h20) (by decide)
        · exact absurd (hv1.symm.trans h21) (by decide)
        · right; ext i; fin_cases i <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨twinRepPath0, rfl⟩
      · exact ⟨twinRepPath2, rfl⟩
  have hP_min : minRepTrellis.PresentsCode repCode2 := by
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    ext w
    simp only [Trellis.mem_code_iff, repCode2, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl⟩
      have he0 := p.edge_mem 0
      have he1 := p.edge_mem 1
      change (p.verts 0, p.verts 1, p.word 0) ∈
        ({((0 : Fin 1), (0 : Fin 2), false), ((0 : Fin 1), (1 : Fin 2), true)} :
          Finset (Fin 1 × Fin 2 × Bool)) at he0
      change (p.verts 1, p.verts 2, p.word 1) ∈
        ({((0 : Fin 2), (0 : Fin 1), false), ((1 : Fin 2), (0 : Fin 1), true)} :
          Finset (Fin 2 × Fin 1 × Bool)) at he1
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0 he1
      rcases he0 with ⟨_, hv1, hw0⟩ | ⟨_, hv1, hw0⟩
      · left; ext i; fin_cases i <;> simp_all
      · right; ext i; fin_cases i <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨minRepPath0, rfl⟩
      · exact ⟨minRepPath1, rfl⟩
  have hR_twin : twinRepTrellis.IsReduced := by
    intro t v
    fin_cases t
    · fin_cases v; exact ⟨twinRepPath0, rfl⟩
    · fin_cases v
      · exact ⟨twinRepPath0, rfl⟩
      · exact ⟨twinRepPath1, rfl⟩
      · exact ⟨twinRepPath2, rfl⟩
    · fin_cases v; exact ⟨twinRepPath0, rfl⟩
  have hNotB : ¬ twinRepTrellis.IsBiproper := by
    intro hB
    have h01 := hB.1 0 (0 : Fin 1) (0 : Fin 3) (1 : Fin 3) false
      (by simp [twinRepTrellis]) (by simp [twinRepTrellis])
    exact absurd h01 (by decide)
  have h0 : ![false, false] ∈ repCode2 := by simp [repCode2]
  have h1 : ![true, true] ∈ repCode2 := by simp [repCode2]
  have h01 : ![false, true] ∉ repCode2 := by
    simp only [repCode2, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ by simpa using congrFun h 1, fun h ↦ by simpa using congrFun h 0⟩
  have hMin := twinRepTrellis.algMerge_isMinimal repCode2_isRectangular hP_twin hR_twin
  have hlt : twinRepTrellis.algMerge.numVertices < twinRepTrellis.numVertices := by
    have hle := hMin.2 minRepTrellis hP_min
    have hmin_v : minRepTrellis.numVertices = 4 := by
      rw [Trellis.numVertices_def, Fin.sum_univ_three]
      decide
    have htwin_v : twinRepTrellis.numVertices = 5 := by
      rw [Trellis.numVertices_def, Fin.sum_univ_three]
      decide
    omega
  exact ⟨repCode2, twinRepTrellis, h0, h1, h01, repCode2_isRectangular,
    hP_twin, hR_twin, hNotB, twinRepTrellis.algMerge_isBiproper, hMin, hlt⟩

/-! ### 3. NDML Viterbi & Forward Sum-Product DP Witnesses (`[[4, 2, 2]]`) -/

private lemma depolarizingProb_quarter_pos (a : Pauli1) :
    0 < depolarizingProb (1 / 4) a := by
  cases a <;> simp
  norm_num

private lemma depolarizingProb_quarter_le_I (a : Pauli1) :
    depolarizingProb (1 / 4) a ≤ depolarizingProb (1 / 4) .I := by
  cases a <;> simp <;> norm_num

private lemma rhoZIII_not_mem_fourQubit_N :
    (![.Z, .I, .I, .I] : Fin 4 → Pauli1) ∉ fourQubitCode.N_group := by
  intro hmem
  have hsyn := (fourQubitCode.syndrome_eq_zero_iff_mem_N_group _).mpr hmem
  rw [← matrixSyndrome_fourQubitCheckMatrix_eq] at hsyn
  have h0 := congrFun hsyn 0
  revert h0
  decide

private lemma channelProb_quarter_rhoZIII :
    channelProb (depolarizingProb (1 / 4)) (![.Z, .I, .I, .I] : Fin 4 → Pauli1) =
      (1 / 12) * (3 / 4) ^ 3 := by
  rw [channelProb_def, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    depolarizingProb_Z, depolarizingProb_I]
  norm_num

private lemma channelProb_quarter_le_rhoZIII {e : Fin 4 → Pauli1} (he : e ≠ 1) :
    channelProb (depolarizingProb (1 / 4)) e ≤
      channelProb (depolarizingProb (1 / 4)) (![.Z, .I, .I, .I] : Fin 4 → Pauli1) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, e i₀ ≠ .I := by
    by_contra hall
    push Not at hall
    exact he (funext hall)
  rw [channelProb_quarter_rhoZIII, channelProb_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hi₀_eq : depolarizingProb (1 / 4) (e i₀) = 1 / 12 := by
    cases h : e i₀ with
    | I => exact absurd h hi₀
    | X | Z | Y => simp; norm_num
  have hrest : (∏ i ∈ Finset.univ.erase i₀, depolarizingProb (1 / 4) (e i)) ≤ (3 / 4) ^ 3 := by
    have hprod_const : (∏ _i ∈ Finset.univ.erase i₀, (3 / 4 : ℝ)) = (3 / 4) ^ 3 := by
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_fin]
    rw [← hprod_const]
    gcongr
    · intro i _
      exact (depolarizingProb_quarter_pos (e i)).le
    · have hle := depolarizingProb_quarter_le_I (e i)
      rw [depolarizingProb_I] at hle
      linarith
  rw [hi₀_eq]
  exact mul_le_mul_of_nonneg_left hrest (by norm_num)

/-- Unconditional joint-hypothesis witness for `viterbi_ndml_correct` on `fourQubitCode`,
memoryless depolarizing noise `p = depolarizingProb (1 / 4)`, nontrivial syndrome coset
`ρ = ![.Z, .I, .I, .I] ∉ fourQubitCode.N_group`, and the relabeled minimal BCJR-Wolf trellis
`T`, showing Viterbi DP optimality and strict dominance over the suboptimal coset codeword
`e_sub = ρ * ![.X, .X, .I, .I]`. -/
theorem viterbi_ndml_fourQubit_witness :
    let p := depolarizingProb (1 / 4)
    let ρ : Fin 4 → Pauli1 := ![.Z, .I, .I, .I]
    let T := (bcjrSyndromeTrellis fourQubitCheckMatrix 0).relabel (relabelCosetEquiv ρ)
    let e_sub := ρ * ![.X, .X, .I, .I]
    ∃ q : T.Path,
      (∀ a : Pauli1, 0 < p a) ∧
      ρ ∉ fourQubitCode.N_group ∧
      T.PresentsCode (cosetMul ρ (fourQubitCode.N_group : Set (Fin 4 → Pauli1))) ∧
      q.word = ρ ∧
      ((∑ t : Fin 4, -Real.log (p (q.word t)) : ℝ) : WithTop ℝ) =
        viterbiCostDP T (fun _ a ↦ -Real.log (p a)) 4 le_rfl (q.verts (Fin.last 4)) ∧
      (∀ e ∈ cosetMul ρ (fourQubitCode.N_group : Set (Fin 4 → Pauli1)),
        channelProb p e ≤ channelProb p q.word) ∧
      e_sub ∈ cosetMul ρ (fourQubitCode.N_group : Set (Fin 4 → Pauli1)) ∧
      channelProb p e_sub < channelProb p ρ := by
  intro p ρ T e_sub
  have hP0 := bcjrSyndromeTrellis_fourQubit_isMinimal.2.2.1
  have hP : T.PresentsCode (cosetMul ρ (fourQubitCode.N_group : Set (Fin 4 → Pauli1))) :=
    relabel_coset_presentsCode hP0 ρ
  have hρ_mem : ρ ∈ cosetMul ρ (fourQubitCode.N_group : Set (Fin 4 → Pauli1)) :=
    ⟨1, fourQubitCode.N_group.one_mem, (mul_one ρ).symm⟩
  obtain ⟨q, hq⟩ := (Trellis.mem_code_iff T).mp (hP.2.symm ▸ hρ_mem)
  have hmax : ∀ e ∈ cosetMul ρ (fourQubitCode.N_group : Set (Fin 4 → Pauli1)),
      channelProb p e ≤ channelProb p q.word := by
    rintro e ⟨h, hh, rfl⟩
    rw [hq]
    refine channelProb_quarter_le_rhoZIII fun h1 ↦ rhoZIII_not_mem_fourQubit_N ?_
    have hinv : (![.Z, .I, .I, .I] : Fin 4 → Pauli1) = h⁻¹ := mul_eq_one_iff_eq_inv.mp h1
    exact hinv ▸ fourQubitCode.N_group.inv_mem hh
  have hviterbi :=
    (viterbi_ndml_correct fourQubitCode p depolarizingProb_quarter_pos ρ hP q).mpr hmax
  have hxx_mem : (![.X, .X, .I, .I] : Fin 4 → Pauli1) ∈ fourQubitCode.N_group := by
    rw [← fourQubitCode.syndrome_eq_zero_iff_mem_N_group, ← matrixSyndrome_fourQubitCheckMatrix_eq]
    decide
  have hesub_mem : e_sub ∈ cosetMul ρ (fourQubitCode.N_group : Set (Fin 4 → Pauli1)) :=
    ⟨![.X, .X, .I, .I], hxx_mem, rfl⟩
  have hlt : channelProb p e_sub < channelProb p ρ := by
    have hesub_eq : e_sub = ![.Y, .X, .I, .I] := by decide
    rw [hesub_eq, channelProb_quarter_rhoZIII, channelProb_def, Fin.prod_univ_four]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, depolarizingProb_Y, depolarizingProb_X]
    norm_num
  exact ⟨q, depolarizingProb_quarter_pos, rhoZIII_not_mem_fourQubit_N, hP, hq, hviterbi,
    hmax, hesub_mem, hlt⟩

/-- Unconditional joint-hypothesis witness for `sumProdDP_eq_sum_codewords` and
`sum_cosetMul_channelProb` on `fourQubitCode` with `p = depolarizingProb (1 / 4)` and
`ρ = ![.Z, .I, .I, .I]`, evaluating the forward sum-product DP on the 4-section prefix
trellis of `fourQubitJointTOF` at the `ℓ = 1` goal vertex and equating it to the shifted
stabilizer coset probability `∑ w ∈ ρ * (1 * S), channelProb p w > 0`. -/
theorem sumProdDP_fourQubit_witness :
    let p := depolarizingProb (1 / 4)
    let ρ : Fin 4 → Pauli1 := ![.Z, .I, .I, .I]
    let T := prefixTrellis (n := 4) (r := 4) (generatorTrellis fourQubitJointTOF)
    ∃ v : T.V (Fin.last 4),
      0 < sumProdDP T (fun t a ↦ p (ρ t * a)) 4 le_rfl v ∧
      sumProdDP T (fun t a ↦ p (ρ t * a)) 4 le_rfl v =
        ∑ w ∈ @Finset.filter (Fin 4 → Pauli1)
          (· ∈ cosetMul ρ (cosetMul (1 : Fin 4 → Pauli1)
            (fourQubitCode.S_group : Set (Fin 4 → Pauli1))))
          (fun _ ↦ Classical.propDecidable _) Finset.univ,
          ∏ i : Fin 4, p (w i) := by
  classical
  intro p ρ T
  obtain ⟨_, hB, hP, _⟩ := fourQubitJointTOF_isMinimalJoint
  obtain ⟨e, he⟩ := hP.2
  let i₀ := (stabilizerQuotientEquiv fourQubitCode).symm 1
  let v := e i₀
  have hcode : stabilizerJointCode fourQubitCode i₀ =
      cosetMul (1 : Fin 4 → Pauli1) (fourQubitCode.S_group : Set (Fin 4 → Pauli1)) :=
    (cosetMul_eq_subgroupJointCode_of_mk fourQubitCode.S_group_le_N_group
      (stabilizerQuotientEquiv fourQubitCode) fourQubitCode.N_group.one_mem
      (by dsimp only [i₀]; rw [Equiv.apply_symm_apply]; rfl)).symm
  have hdp := sumProdDP_eq_sum_codewords hP.1 hB.1 (fun t a ↦ p (ρ t * a)) v
    (cosetMul (1 : Fin 4 → Pauli1) (fourQubitCode.S_group : Set (Fin 4 → Pauli1)))
    (fun c ↦ by
      rw [← hcode, ← he i₀, Trellis.mem_subtrellisGoal_code])
  have hcoset := sum_cosetMul_channelProb fourQubitCode p ρ (1 : Fin 4 → Pauli1)
  have heq : sumProdDP T (fun t a ↦ p (ρ t * a)) 4 le_rfl v =
      ∑ w ∈ @Finset.filter (Fin 4 → Pauli1)
        (· ∈ cosetMul ρ (cosetMul (1 : Fin 4 → Pauli1)
          (fourQubitCode.S_group : Set (Fin 4 → Pauli1))))
        (fun _ ↦ Classical.propDecidable _) Finset.univ,
        ∏ i : Fin 4, p (w i) :=
    hdp.trans (by convert hcoset.symm)
  have hpos : 0 < sumProdDP T (fun t a ↦ p (ρ t * a)) 4 le_rfl v := by
    rw [heq]
    refine Finset.sum_pos' (fun w _ ↦ Finset.prod_nonneg fun i _ ↦
        (depolarizingProb_quarter_pos (w i)).le)
      ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨1, ⟨1, fourQubitCode.S_group.one_mem, rfl⟩, (mul_one ρ).symm⟩⟩,
        Finset.prod_pos fun i _ ↦ depolarizingProb_quarter_pos (ρ i)⟩
  exact ⟨v, hpos, heq⟩

/-- Unconditional joint-hypothesis witness for `dml_sumProdDP_of_isMinimalJoint` on
`fourQubitCode`, verifying that the minimal multi-goal trellis `prefixTrellis
(generatorTrellis fourQubitJointTOF)` computes every shifted stabilizer-coset probability
`∑ w ∈ ρ * C_i, channelProb p w` simultaneously for `p = depolarizingProb (1 / 4)` and
`ρ = ![.Z, .I, .I, .I]`. -/
theorem dml_sumProdDP_fourQubit_witness :
    let p := depolarizingProb (1 / 4)
    let ρ : Fin 4 → Pauli1 := ![.Z, .I, .I, .I]
    let T := prefixTrellis (n := 4) (r := 4) (generatorTrellis fourQubitJointTOF)
    ∃ e : Fin (2 ^ (2 * 2)) ≃ T.V (Fin.last 4), ∀ i : Fin (2 ^ (2 * 2)),
      ∀ [DecidablePred (· ∈ cosetMul ρ (stabilizerJointCode fourQubitCode i))],
      sumProdDP T (fun t a ↦ p (ρ t * a)) 4 le_rfl (e i) =
        ∑ u ∈ Finset.univ.filter (· ∈ cosetMul ρ (stabilizerJointCode fourQubitCode i)),
          channelProb p u :=
  dml_sumProdDP_of_isMinimalJoint fourQubitCode (depolarizingProb (1 / 4))
    ![.Z, .I, .I, .I] fourQubitJointTOF_isMinimalJoint.2.2.2.1

/-- Unconditional joint-hypothesis witness for `bcjrMultiGoalTrellis_stabilizer_isMinimal` on
`fourQubitCode` with logical generators `fourQubitGL`, showing the BCJR-Wolf multi-goal trellis
is minimal and isomorphic to the `101`-vertex, `148`-edge `fourQubitJointTOF` prefix trellis. -/
theorem bcjrMultiGoalTrellis_stabilizer_fourQubit_witness :
    let T := bcjrMultiGoalTrellis (Matrix.of fourQubitCode.effGen) (Matrix.of fourQubitGL)
    T.PresentsJointCode (stabilizerJointCode fourQubitCode) ∧
      T.IsMinimalJoint (stabilizerJointCode fourQubitCode) ∧
      T.numVertices = 101 ∧ T.numEdges = 148 := by
  have hgen : Subgroup.closure (Set.range (Fin.append fourQubitCode.effGen fourQubitGL)) =
      fourQubitCode.N_group := by
    have hgs : fourQubitCode.effGen = fourQubitGS := by
      funext i; fin_cases i
      · change effOfPauli (equivPauliQubitGroup 4 (0, fun _ ↦ true, fun _ ↦ false)) =
          ![.X, .X, .X, .X]
        rw [effOfPauli_equiv_eq]; decide
      · change effOfPauli (equivPauliQubitGroup 4 (0, fun _ ↦ false, fun _ ↦ true)) =
          ![.Z, .Z, .Z, .Z]
        rw [effOfPauli_equiv_eq]; decide
    rw [hgs, ← fourQubitTOFMatrix_closure]
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · change Fin.append fourQubitGS fourQubitGL 0 ∈ _
        rw [show Fin.append fourQubitGS fourQubitGL 0 =
            fourQubitTOFMatrix 0 * fourQubitTOFMatrix 4 by decide]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨0, rfl⟩)
          (Subgroup.subset_closure ⟨4, rfl⟩)
      · change Fin.append fourQubitGS fourQubitGL 1 ∈ _
        rw [show Fin.append fourQubitGS fourQubitGL 1 =
            fourQubitTOFMatrix 1 * fourQubitTOFMatrix 5 by decide]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨1, rfl⟩)
          (Subgroup.subset_closure ⟨5, rfl⟩)
      · exact Subgroup.subset_closure ⟨2, rfl⟩
      · exact Subgroup.subset_closure ⟨3, rfl⟩
      · exact Subgroup.subset_closure ⟨4, rfl⟩
      · exact Subgroup.subset_closure ⟨5, rfl⟩
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · change fourQubitTOFMatrix 0 ∈ _
        rw [show fourQubitTOFMatrix 0 =
            Fin.append fourQubitGS fourQubitGL 0 * Fin.append fourQubitGS fourQubitGL 4 by decide]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨0, rfl⟩)
          (Subgroup.subset_closure ⟨4, rfl⟩)
      · change fourQubitTOFMatrix 1 ∈ _
        rw [show fourQubitTOFMatrix 1 =
            Fin.append fourQubitGS fourQubitGL 1 * Fin.append fourQubitGS fourQubitGL 5 by decide]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨1, rfl⟩)
          (Subgroup.subset_closure ⟨5, rfl⟩)
      · exact Subgroup.subset_closure ⟨2, rfl⟩
      · exact Subgroup.subset_closure ⟨3, rfl⟩
      · exact Subgroup.subset_closure ⟨4, rfl⟩
      · exact Subgroup.subset_closure ⟨5, rfl⟩
  have hbcjr := bcjrMultiGoalTrellis_stabilizer_isMinimal fourQubitCode fourQubitGL hgen
  have hJ := fourQubitJointTOF_isMinimalJoint
  obtain ⟨e⟩ := hbcjr.2.2.1 _ hJ.2.2.2.1
  exact ⟨hbcjr.1, hbcjr.2.1, e.numVertices_eq.trans hJ.2.2.2.2.1,
    e.numEdges_eq.trans hJ.2.2.2.2.2.1⟩

/-- Unconditional joint-hypothesis witness for `algMerge_extended_presentsJointCode` on
`fourQubitCode`, starting from the minimal stabilizer trellis `generatorTrellis fourQubitGS` and
obtaining the unique `101`-vertex, `148`-edge minimal multi-goal trellis via twin merging. -/
theorem algMerge_extendJointTrellis_fourQubit_witness :
    ∃ (T : Trellis.{0, 0} 4 (fun _ ↦ Pauli1)),
      T.PresentsJointCode (stabilizerJointCode fourQubitCode) ∧
      T.IsReduced ∧ T.IsBiproper ∧
      T.IsMinimalJoint (stabilizerJointCode fourQubitCode) ∧
      T.numVertices = 101 ∧ T.numEdges = 148 := by
  have hS : Subgroup.closure (Set.range fourQubitGS) = fourQubitCode.S_group := by
    rw [fourQubitCode.S_group_eq_closure]
    have hgs : fourQubitCode.effGen = fourQubitGS := by
      funext i; fin_cases i
      · change effOfPauli (equivPauliQubitGroup 4 (0, fun _ ↦ true, fun _ ↦ false)) =
          ![.X, .X, .X, .X]
        rw [effOfPauli_equiv_eq]; decide
      · change effOfPauli (equivPauliQubitGroup 4 (0, fun _ ↦ false, fun _ ↦ true)) =
          ![.Z, .Z, .Z, .Z]
        rw [effOfPauli_equiv_eq]; decide
    rw [hgs]
  have hP_S : (generatorTrellis fourQubitGS).PresentsCode
      (fourQubitCode.S_group : Set (Fin 4 → Pauli1)) :=
    hS ▸ generatorTrellis_presentsCode fourQubitGS
  have hm := algMerge_extended_presentsJointCode fourQubitCode.S_group_le_N_group
    (stabilizerQuotientEquiv fourQubitCode) hP_S (generatorTrellis_isReduced fourQubitGS)
  have hJ := fourQubitJointTOF_isMinimalJoint
  obtain ⟨e⟩ := hm.2.2.2.2 _ hJ.2.2.2.1
  exact ⟨_, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1,
    e.numVertices_eq.trans hJ.2.2.2.2.1, e.numEdges_eq.trans hJ.2.2.2.2.2.1⟩

/-- Unconditional joint-hypothesis witness for `css_trellis_dml_independent_optimality` on the
`[[4, 2, 2]]` CSS code (`fourEvenCode`) with independent `X`/`Z` flip probabilities `1 / 4`,
confirming separate minimal-trellis sum-product decoding achieves global DML optimality. -/
theorem css_trellis_dml_fourEven_witness :
    let pX : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
    let pZ : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
    let ρ_X : Fin 4 → Pauli1 := ![.X, .I, .I, .I]
    let ρ_Z : Fin 4 → Pauli1 := ![.Z, .I, .I, .I]
    ∃ (i_X i_Z : Fin (2 ^ cssDim fourEvenCode fourEvenCode)),
      ∀ ℓ' ∈ (cssStabilizerCode fourEvenCode fourEvenCode fourEven_dual_le).N_group,
        (∑ w ∈ @Finset.filter _ (· ∈ cosetMul (ρ_X * ρ_Z)
              (cosetMul ℓ' ((cssStabilizerCode fourEvenCode fourEvenCode fourEven_dual_le).S_group :
                Set (Fin 4 → Pauli1))))
              (Classical.decPred _) Finset.univ, channelProb (independentXZProb pX pZ) w) ≤
          ∑ w ∈ @Finset.filter _ (· ∈ cosetMul (ρ_X * ρ_Z)
              (cosetMul (cssXRep fourEvenCode fourEvenCode fourEven_dual_le i_X *
                  cssZRep fourEvenCode fourEvenCode fourEven_dual_le i_Z)
                ((cssStabilizerCode fourEvenCode fourEvenCode fourEven_dual_le).S_group :
                  Set (Fin 4 → Pauli1))))
              (Classical.decPred _) Finset.univ, channelProb (independentXZProb pX pZ) w := by
  intro pX pZ ρ_X ρ_Z
  have hMinX := fourEvenTrellisX_isMinimal.2.2.2.1
  have hMinZ := fourEvenTrellisZ_isMinimal.2.2.2.1
  obtain ⟨e_X, he_X⟩ := hMinX.1.2
  obtain ⟨e_Z, he_Z⟩ := hMinZ.1.2
  have hne : (Finset.univ : Finset (Fin (2 ^ cssDim fourEvenCode fourEvenCode))).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero (by positivity)⟩, Finset.mem_univ _⟩
  obtain ⟨i_X, _, hi_X⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ sumProdDP fourEvenTrellisX (fun t a ↦ independentXZProb pX pZ (ρ_X t * a)) 4 le_rfl
      (e_X j)) hne
  obtain ⟨i_Z, _, hi_Z⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ sumProdDP fourEvenTrellisZ (fun t a ↦ independentXZProb pX pZ (ρ_Z t * a)) 4 le_rfl
      (e_Z j)) hne
  have hp0 : 0 < independentXZProb pX pZ .I := by
    change 0 < independentXZProb pX pZ (Pauli1.ofBool false false)
    rw [independentXZProb_apply]; norm_num [pX, pZ]
  have hρX : IsPureX ρ_X :=
    (by decide : ρ_X = cssXVec ![1, 0, 0, 0]) ▸ cssXVec_isPureX _
  have hρZ : IsPureZ ρ_Z :=
    (by decide : ρ_Z = cssZVec ![1, 0, 0, 0]) ▸ cssZVec_isPureZ _
  refine ⟨i_X, i_Z, fun ℓ' hℓ' ↦ ?_⟩
  exact css_trellis_dml_independent_optimality fourEvenCode fourEvenCode fourEven_dual_le
    pX pZ (fun b ↦ by cases b <;> norm_num [pX]) (fun b ↦ by cases b <;> norm_num [pZ])
    hp0 hρX hρZ hMinX hMinZ e_X he_X e_Z he_Z
    (fun j ↦ hi_X j (Finset.mem_univ j)) (fun j ↦ hi_Z j (Finset.mem_univ j)) hℓ'

end Papers.arxiv_2410_07897
