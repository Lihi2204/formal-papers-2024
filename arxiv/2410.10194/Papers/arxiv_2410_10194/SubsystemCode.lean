module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouédyn Baspin, Dominic Williamson, "Wire
   Codes", arXiv:2410.10194, https://arxiv.org/abs/2410.10194, DOI:
   https://doi.org/10.22331/q-2026-04-24-2083. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Subsystem Codes, Presented Stabilizer Codes, Locality, and Bravyi's Bounds

This module defines quantum subsystem codes and check-presented stabilizer and subsystem codes on
the canonical multi-qubit Pauli group `InformationTheory.Coding.PauliOp` from `PaperLib`,
formalizes bare and dressed logical operators, logical qubit dimension $k$, dressed minimum
distance $d$, multi-block replication, graph locality, and proves the Bravyi (2011) union lemma
and correctability dimension bound $k \le n - |M|$ under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2410_10194.NonTrivPauli`: single-qubit non-identity Pauli types `X`, `Y`, `Z`.
* `Papers.arxiv_2410_10194.SubsystemCode`: quantum subsystem code specified by a Pauli gauge
  subgroup $\mathcal{G} \le \mathcal{P}_n$, with bare logicals $\mathcal{N}(\mathcal{G}) \setminus
  \mathcal{G}$, dressed logicals $(\mathcal{N}(\mathcal{G}) \cdot \mathcal{G}) \setminus
  \mathcal{G}$, logical qubit count $k$, and dressed minimum distance $d$.
* `Papers.arxiv_2410_10194.PresentedStabilizerCode`,
  `Papers.arxiv_2410_10194.PresentedSubsystemCode`: check-presented stabilizer and subsystem
  codes tracking check weights, multi-qubit degrees (excluding single-qubit checks), and graph
  locality `IsLocalOnGraph`.

## Main results

* `Papers.arxiv_2410_10194.SubsystemCode.two_mul_numLogicalQubits`: exact evenness
  $2k = \dim_{\mathbb{F}_2}(G^\perp / (G \cap G^\perp))$.
* `Papers.arxiv_2410_10194.SubsystemCode.isBareCorrectable_biUnion_of_generator_separated`:
  gauge-generator-separated multi-region bare-correctability union lemma (Bravyi 2011).
* `Papers.arxiv_2410_10194.SubsystemCode.numLogicalQubits_le_card_sub_of_isBareCorrectable`:
  dimension bound $k \le n - |M|$ for any bare-correctable region $M$ (Bravyi 2011).
* `Papers.arxiv_2410_10194.SubsystemCode.numLogicalQubits_replicate` and
  `Papers.arxiv_2410_10194.SubsystemCode.minDist_replicate`: parameters of multi-block
  replicated subsystem codes.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.10194`), Section 3
(lines 884–904) and Appendix A (line 1102).
-/

public section

noncomputable section

open Finset Submodule InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2410_10194

/-! ### 1. Non-trivial single-qubit Pauli operators -/

/-- Non-identity single-qubit Pauli operator types `X`, `Y`, `Z`. -/
inductive NonTrivPauli : Type
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

namespace NonTrivPauli

/-- Fintype instance on `NonTrivPauli` with elements `{X, Y, Z}`. -/
instance instFintype : Fintype NonTrivPauli where
  elems := {.X, .Y, .Z}
  complete := by rintro (_ | _ | _) <;> simp

@[simp] theorem card : Fintype.card NonTrivPauli = 3 := by decide

/-- Binary symplectic coordinate `(x, z) ∈ ZMod 2 × ZMod 2` of a non-trivial Pauli type. -/
def toSymp : NonTrivPauli → ZMod 2 × ZMod 2
  | .X => (1, 0)
  | .Y => (1, 1)
  | .Z => (0, 1)

@[simp] theorem toSymp_X : toSymp .X = (1, 0) := by rfl
@[simp] theorem toSymp_Y : toSymp .Y = (1, 1) := by rfl
@[simp] theorem toSymp_Z : toSymp .Z = (0, 1) := by rfl

theorem toSymp_ne_zero (p : NonTrivPauli) : p.toSymp ≠ 0 := by
  cases p <;> decide

theorem toSymp_injective : Function.Injective toSymp := by
  intro p q h; cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

/-- Classify a binary symplectic coordinate `(x, z)` as `none` (identity) or `some p`. -/
def ofSymp (v : ZMod 2 × ZMod 2) : Option NonTrivPauli :=
  if v.1 = 0 then
    if v.2 = 0 then none else some .Z
  else
    if v.2 = 0 then some .X else some .Y

@[simp] theorem ofSymp_zero : ofSymp 0 = none := by rfl

@[simp] theorem ofSymp_toSymp (p : NonTrivPauli) : ofSymp p.toSymp = some p := by
  cases p <;> decide

theorem ofSymp_eq_none_iff {v : ZMod 2 × ZMod 2} : ofSymp v = none ↔ v = 0 := by
  rcases v with ⟨a, b⟩
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem ofSymp_eq_some_iff {v : ZMod 2 × ZMod 2} {p : NonTrivPauli} :
    ofSymp v = some p ↔ v = p.toSymp := by
  rcases v with ⟨a, b⟩
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> cases p <;> decide

/-- Single-qubit Pauli operator `P_q` supported only on coordinate `q`. -/
def singleOp {ι : Type*} [DecidableEq ι] (q : ι) (p : NonTrivPauli) : PauliOp ι :=
  ⟨0, fun i ↦ if i = q then p.toSymp.1 else 0, fun i ↦ if i = q then p.toSymp.2 else 0⟩

theorem symplecticVec_singleOp {ι : Type*} [DecidableEq ι] (q i : ι) (p : NonTrivPauli) :
    (singleOp q p).symplecticVec i = if i = q then p.toSymp else 0 := by
  by_cases h : i = q <;> simp [singleOp, h]

@[simp] theorem support_singleOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι) (p : NonTrivPauli) : (singleOp q p).support = {q} := by
  ext i
  rw [PauliOp.mem_support_iff_symplecticVec_ne_zero, symplecticVec_singleOp, Finset.mem_singleton]
  by_cases h : i = q
  · subst h; simp [p.toSymp_ne_zero]
  · simp [h]

@[simp] theorem weight_singleOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι) (p : NonTrivPauli) : (singleOp q p).weight = 1 := by
  rw [PauliOp.weight_def, support_singleOp, Finset.card_singleton]

end NonTrivPauli

/-! ### 2. Symplectic linear algebra helpers over `ZMod 2` -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma symp_add_self {ι : Type*} (v : ι → ZMod 2 × ZMod 2) : v + v = 0 := by
  ext q <;> exact zmod2_add_self _

/-- Every vector is symplectically self-orthogonal under `PauliOp.symplecticBilin`. -/
theorem symplecticInner_self {ι : Type*} [Fintype ι] (v : ι → ZMod 2 × ZMod 2) :
    PauliOp.symplecticInner v v = 0 := by
  rw [PauliOp.symplecticInner_def]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [mul_comm (v q).2 (v q).1]
  exact zmod2_add_self _

/-- The binary symplectic orthogonal of an intersection equals the supremum of orthogonals. -/
theorem orthogonal_inf_symplecticBilin {ι : Type*} [Fintype ι]
    (A B : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) :
    PauliOp.symplecticBilin.orthogonal (A ⊓ B) =
      PauliOp.symplecticBilin.orthogonal A ⊔ PauliOp.symplecticBilin.orthogonal B := by
  have hnd := PauliOp.nondegenerate_symplecticBilin (ι := ι)
  have hrefl := PauliOp.isRefl_symplecticBilin (ι := ι)
  have hsup :
      PauliOp.symplecticBilin.orthogonal
          (PauliOp.symplecticBilin.orthogonal A ⊔ PauliOp.symplecticBilin.orthogonal B) =
        A ⊓ B := by
    have h1 :
        PauliOp.symplecticBilin.orthogonal
            (PauliOp.symplecticBilin.orthogonal A ⊔ PauliOp.symplecticBilin.orthogonal B) =
          PauliOp.symplecticBilin.orthogonal (PauliOp.symplecticBilin.orthogonal A) ⊓
            PauliOp.symplecticBilin.orthogonal (PauliOp.symplecticBilin.orthogonal B) := by
      ext x
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf]
      refine ⟨fun h ↦ ⟨fun u hu ↦ h u (Submodule.mem_sup_left hu),
        fun v hv ↦ h v (Submodule.mem_sup_right hv)⟩, fun ⟨hA, hB⟩ w hw ↦ ?_⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
      simp only [map_add, LinearMap.add_apply, hA u hu, hB v hv, add_zero]
    rw [h1, PauliOp.symplecticBilin.orthogonal_orthogonal hnd hrefl,
      PauliOp.symplecticBilin.orthogonal_orthogonal hnd hrefl]
  rw [← hsup, PauliOp.symplecticBilin.orthogonal_orthogonal hnd hrefl]

/-- A finite-dimensional `ZMod 2`-vector space carrying a nondegenerate alternating bilinear form
has even `finrank`. -/
private lemma even_finrank_of_nondegenerate_alternating :
    ∀ {n : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
      (B : LinearMap.BilinForm (ZMod 2) V),
      Module.finrank (ZMod 2) V = n →
      (∀ v, B v v = 0) →
      (∀ u v, B u v = B v u) →
      (∀ u, (∀ v, B u v = 0) → u = 0) →
      Even n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ B hdim halt hsym hnd
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, rfl⟩
    · have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (hdim ▸ hn)
      obtain ⟨u, hu0⟩ := exists_ne (0 : V)
      have hexv : ∃ v : V, B u v ≠ 0 := by
        by_contra h
        push Not at h
        exact hu0 (hnd u h)
      obtain ⟨v, huv_ne⟩ := hexv
      have huv : B u v = 1 := (zmod2_cases (B u v)).resolve_left huv_ne
      have hvu : B v u = 1 := (hsym v u).trans huv
      let U : Submodule (ZMod 2) V :=
        { carrier := {w | B u w = 0 ∧ B v w = 0}
          add_mem' := fun {a b} ha hb ↦ by simp [ha.1, hb.1, ha.2, hb.2]
          zero_mem' := by simp
          smul_mem' := fun c {a} ha ↦ by simp [ha.1, ha.2] }
      let P : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {u, v}
      have hinf : P ⊓ U = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hxP, hxU⟩
        change x ∈ Submodule.span (ZMod 2) {u, v} at hxP
        rw [Submodule.mem_span_pair] at hxP
        obtain ⟨a, b, rfl⟩ := hxP
        have h1 : B u (a • u + b • v) = b := by
          simp [halt, huv]
        have h2 : B v (a • u + b • v) = a := by
          simp [halt, hvu]
        have hb0 : b = 0 := h1.symm.trans hxU.1
        have ha0 : a = 0 := h2.symm.trans hxU.2
        simp [ha0, hb0]
      have hsup : P ⊔ U = ⊤ := by
        rw [eq_top_iff]
        intro w _
        let a : ZMod 2 := B v w
        let b : ZMod 2 := B u w
        have hp : a • u + b • v ∈ P := by
          change a • u + b • v ∈ Submodule.span (ZMod 2) {u, v}
          rw [Submodule.mem_span_pair]
          exact ⟨a, b, rfl⟩
        have hu' : w + (a • u + b • v) ∈ U := by
          constructor
          · simp only [map_add, map_smul, smul_eq_mul, halt, mul_zero, zero_add, huv, mul_one, b]
            exact zmod2_add_self _
          · simp only [map_add, map_smul, smul_eq_mul, halt, mul_zero, add_zero, hvu, mul_one, a]
            exact zmod2_add_self _
        have hadd : (a • u + b • v) + (w + (a • u + b • v)) = w := by
          have h2x : ∀ z : V, z + z = 0 := fun z ↦ by
            have := add_smul (1 : ZMod 2) 1 z
            rw [one_smul, zmod2_add_self, zero_smul] at this
            exact this.symm
          rw [add_left_comm, h2x, add_zero]
        rw [← hadd]
        exact Submodule.add_mem_sup hp hu'
      have hdimP : Module.finrank (ZMod 2) P = 2 := by
        have hli : LinearIndependent (ZMod 2) ![u, v] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc i
          have hsum : c 0 • u + c 1 • v = 0 := by simpa [Fin.sum_univ_two] using hc
          have h1 := congrArg (B u) hsum
          have h2 := congrArg (B v) hsum
          simp [halt, huv, hvu] at h1 h2
          fin_cases i <;> simpa using ‹_›
        have hsp : Submodule.span (ZMod 2) (Set.range ![u, v]) = P := by
          congr 1; ext x; simp [or_comm]
        rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
      have hsum_dim : Module.finrank (ZMod 2) P + Module.finrank (ZMod 2) U = n := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq P U
        rw [hsup, hinf, finrank_top, finrank_bot, add_zero, hdim] at h
        exact h.symm
      have hU_lt : Module.finrank (ZMod 2) U < n := by omega
      let BU : LinearMap.BilinForm (ZMod 2) U :=
        B.comp U.subtype U.subtype
      have hBU_alt : ∀ x : U, BU x x = 0 := fun x ↦ halt x.1
      have hBU_sym : ∀ x y : U, BU x y = BU y x := fun x y ↦ hsym x.1 y.1
      have hBU_nd : ∀ x : U, (∀ y : U, BU x y = 0) → x = 0 := by
        intro x hx
        apply Subtype.ext
        apply hnd x.1
        intro w
        have hw : w ∈ P ⊔ U := hsup ▸ Submodule.mem_top
        obtain ⟨p, hp, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
        rw [map_add]
        have hxp : B x.1 p = 0 := by
          rw [Submodule.mem_span_pair] at hp
          obtain ⟨a, b, rfl⟩ := hp
          simp [hsym x.1 u, hsym x.1 v, x.2.1, x.2.2]
        have hxy : B x.1 y = 0 := hx ⟨y, hy⟩
        rw [hxp, hxy, add_zero]
      have hU_even : Even (Module.finrank (ZMod 2) U) :=
        ih _ hU_lt BU rfl hBU_alt hBU_sym hBU_nd
      have hn_eq : n = 2 + Module.finrank (ZMod 2) U := by omega
      rw [hn_eq]
      exact even_two.add hU_even

/-! ### 3. Quantum subsystem codes -/

/-- A quantum subsystem code on qubit set `ι`, specified by its Pauli gauge subgroup
`gauge : Subgroup (PauliOp ι)`. -/
@[ext]
structure SubsystemCode (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Gauge subgroup $\mathcal{G} \le \mathcal{P}_\iota$. -/
  gauge : Subgroup (PauliOp ι)

namespace SubsystemCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- View a `StabilizerCode ι` as a `SubsystemCode ι` whose gauge group is its stabilizer group. -/
def ofStabilizerCode (C : StabilizerCode ι) : SubsystemCode ι where
  gauge := C.stabilizer

@[simp] theorem gauge_ofStabilizerCode (C : StabilizerCode ι) :
    (ofStabilizerCode C).gauge = C.stabilizer := by rfl

/-- Binary symplectic image `PauliOp.symplecticVec '' C.gauge` of the gauge group. -/
def gaugeSymplectic (C : SubsystemCode ι) : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2) where
  carrier := PauliOp.symplecticVec '' (C.gauge : Set (PauliOp ι))
  add_mem' := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact ⟨P * Q, C.gauge.mul_mem hP hQ, PauliOp.symplecticVec_mul P Q⟩
  zero_mem' := ⟨1, C.gauge.one_mem, PauliOp.symplecticVec_one⟩
  smul_mem' c := by
    rintro _ ⟨P, hP, rfl⟩
    rcases zmod2_cases c with rfl | rfl
    · simpa using ⟨1, C.gauge.one_mem, PauliOp.symplecticVec_one⟩
    · simpa using ⟨P, hP, rfl⟩

theorem mem_gaugeSymplectic_iff {C : SubsystemCode ι} {v : ι → ZMod 2 × ZMod 2} :
    v ∈ C.gaugeSymplectic ↔ ∃ P ∈ C.gauge, P.symplecticVec = v := Iff.rfl

@[simp] theorem gaugeSymplectic_ofStabilizerCode (C : StabilizerCode ι) :
    (ofStabilizerCode C).gaugeSymplectic = C.symplecticSubspace := by
  ext v
  rw [mem_gaugeSymplectic_iff, StabilizerCode.mem_symplecticSubspace_iff, gauge_ofStabilizerCode]

/-- Centralizer $\mathcal{N}(\mathcal{G})$ of the gauge group in `PauliOp ι`. -/
def centralizer (C : SubsystemCode ι) : Subgroup (PauliOp ι) :=
  Subgroup.centralizer (C.gauge : Set (PauliOp ι))

/-- Symplectic orthogonal $G^\perp$ of the gauge symplectic subspace. -/
def centralizerSymplectic (C : SubsystemCode ι) : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2) :=
  PauliOp.symplecticBilin.orthogonal C.gaugeSymplectic

theorem centralizerSymplectic_eq (C : SubsystemCode ι) :
    C.centralizerSymplectic = PauliOp.symplecticBilin.orthogonal C.gaugeSymplectic := by rfl

theorem mem_centralizerSymplectic_iff_orth {C : SubsystemCode ι} {v : ι → ZMod 2 × ZMod 2} :
    v ∈ C.centralizerSymplectic ↔
      ∀ u ∈ C.gaugeSymplectic, PauliOp.symplecticBilin u v = 0 := Iff.rfl

theorem mem_centralizer_iff_mem_centralizerSymplectic {C : SubsystemCode ι} {P : PauliOp ι} :
    P ∈ C.centralizer ↔ P.symplecticVec ∈ C.centralizerSymplectic := by
  rw [centralizer, Subgroup.mem_centralizer_iff, centralizerSymplectic,
    LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · rintro h _ ⟨Q, hQ, rfl⟩
    rw [PauliOp.symplecticBilin_apply, ← PauliOp.commute_iff_symplecticInner_eq_zero]
    exact h Q hQ
  · intro h Q hQ
    rw [← commute_iff_eq, PauliOp.commute_iff_symplecticInner_eq_zero,
      ← PauliOp.symplecticBilin_apply]
    exact h Q.symplecticVec ⟨Q, hQ, rfl⟩

/-- Stabilizer symplectic subspace $S = G \cap G^\perp$ of the subsystem code. -/
def stabilizerSymplectic (C : SubsystemCode ι) : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2) :=
  C.gaugeSymplectic ⊓ C.centralizerSymplectic

theorem stabilizerSymplectic_eq (C : SubsystemCode ι) :
    C.stabilizerSymplectic = C.gaugeSymplectic ⊓ C.centralizerSymplectic := by rfl

theorem mem_stabilizerSymplectic_iff {C : SubsystemCode ι} {v : ι → ZMod 2 × ZMod 2} :
    v ∈ C.stabilizerSymplectic ↔
      v ∈ C.gaugeSymplectic ∧ v ∈ C.centralizerSymplectic := Iff.rfl

theorem stabilizerSymplectic_le_gaugeSymplectic (C : SubsystemCode ι) :
    C.stabilizerSymplectic ≤ C.gaugeSymplectic := inf_le_left

theorem stabilizerSymplectic_le_centralizerSymplectic (C : SubsystemCode ι) :
    C.stabilizerSymplectic ≤ C.centralizerSymplectic := inf_le_right

/-- The symplectic subspace of dressed logicals $S^\perp = G^\perp + G$. -/
theorem orthogonal_stabilizerSymplectic (C : SubsystemCode ι) :
    PauliOp.symplecticBilin.orthogonal C.stabilizerSymplectic =
      C.centralizerSymplectic ⊔ C.gaugeSymplectic := by
  rw [stabilizerSymplectic, orthogonal_inf_symplecticBilin, centralizerSymplectic,
    PauliOp.symplecticBilin.orthogonal_orthogonal PauliOp.nondegenerate_symplecticBilin
      PauliOp.isRefl_symplecticBilin]

/-- `C.stabilizerSymplectic` is isotropic, so it induces a canonical `StabilizerCode ι`. -/
theorem isIsotropic_stabilizerSymplectic (C : SubsystemCode ι) :
    ∀ u ∈ C.stabilizerSymplectic, ∀ v ∈ C.stabilizerSymplectic,
      PauliOp.symplecticInner u v = 0 := fun u hu v hv ↦ by
  rw [← PauliOp.symplecticBilin_apply]
  exact hv.2 u hu.1

/-- Evenness of $\dim_{\mathbb{F}_2}(G^\perp) - \dim_{\mathbb{F}_2}(G \cap G^\perp)$. -/
theorem even_finrank_centralizerSymplectic_sub_stabilizerSymplectic (C : SubsystemCode ι) :
    Even (Module.finrank (ZMod 2) C.centralizerSymplectic -
      Module.finrank (ZMod 2) C.stabilizerSymplectic) := by
  let S_sub : Submodule (ZMod 2) C.centralizerSymplectic :=
    C.stabilizerSymplectic.comap C.centralizerSymplectic.subtype
  let Q := C.centralizerSymplectic ⧸ S_sub
  have hS_finrank : Module.finrank (ZMod 2) S_sub =
      Module.finrank (ZMod 2) C.stabilizerSymplectic := by
    have hle : C.stabilizerSymplectic ≤ C.centralizerSymplectic := inf_le_right
    have heq : S_sub.map C.centralizerSymplectic.subtype = C.stabilizerSymplectic := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr hle]
    rw [← heq]
    exact (Submodule.equivMapOfInjective C.centralizerSymplectic.subtype
      C.centralizerSymplectic.injective_subtype S_sub).finrank_eq
  have hQ_finrank : Module.finrank (ZMod 2) Q =
      Module.finrank (ZMod 2) C.centralizerSymplectic -
        Module.finrank (ZMod 2) C.stabilizerSymplectic := by
    have h : Module.finrank (ZMod 2) Q + Module.finrank (ZMod 2) S_sub =
        Module.finrank (ZMod 2) C.centralizerSymplectic :=
      Submodule.finrank_quotient_add_finrank S_sub
    have hle : Module.finrank (ZMod 2) C.stabilizerSymplectic ≤
        Module.finrank (ZMod 2) C.centralizerSymplectic :=
      Submodule.finrank_mono C.stabilizerSymplectic_le_centralizerSymplectic
    rw [hS_finrank] at h
    omega
  have hkill : ∀ x : C.centralizerSymplectic, x ∈ S_sub →
      ∀ y : C.centralizerSymplectic, PauliOp.symplecticBilin x.1 y.1 = 0 := fun x hx y ↦
    y.2 x.1 hx.1
  let B0 : LinearMap.BilinForm (ZMod 2) C.centralizerSymplectic :=
    PauliOp.symplecticBilin.comp C.centralizerSymplectic.subtype C.centralizerSymplectic.subtype
  let B1 : C.centralizerSymplectic →ₗ[ZMod 2] (Q →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun x ↦ S_sub.liftQ (B0 x) (by
        intro y hy
        change PauliOp.symplecticBilin x.1 y.1 = 0
        rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_comm,
          ← PauliOp.symplecticBilin_apply]
        exact hkill y hy x)
      map_add' := fun x₁ x₂ ↦ by
        ext y; simp [B0]
      map_smul' := fun c x ↦ by
        ext y; simp [B0] }
  let BQ : LinearMap.BilinForm (ZMod 2) Q :=
    S_sub.liftQ B1 (by
      intro x hx
      ext y
      exact hkill x hx y)
  have hBQ_mk : ∀ x y : C.centralizerSymplectic,
      BQ (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
        PauliOp.symplecticInner x.1 y.1 := fun x y ↦ PauliOp.symplecticBilin_apply x.1 y.1
  refine even_finrank_of_nondegenerate_alternating BQ hQ_finrank ?_ ?_ ?_
  · intro q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [hBQ_mk]; exact symplecticInner_self x.1
  · intro q₁ q₂
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    rw [hBQ_mk, hBQ_mk]; exact PauliOp.symplecticInner_comm x.1 y.1
  · intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    have hx_orth : x.1 ∈
        PauliOp.symplecticBilin.orthogonal (PauliOp.symplecticBilin.orthogonal C.gaugeSymplectic) :=
      fun y hy ↦ by
        have hq' := hq (Submodule.Quotient.mk ⟨y, hy⟩)
        rw [hBQ_mk, PauliOp.symplecticInner_comm, ← PauliOp.symplecticBilin_apply] at hq'
        exact hq'
    rw [PauliOp.symplecticBilin.orthogonal_orthogonal PauliOp.nondegenerate_symplecticBilin
      PauliOp.isRefl_symplecticBilin] at hx_orth
    exact ⟨hx_orth, x.2⟩

/-- Number of encoded logical qubits
$k = \frac{1}{2}(\dim_{\mathbb{F}_2} G^\perp - \dim_{\mathbb{F}_2}(G \cap G^\perp))$. -/
def numLogicalQubits (C : SubsystemCode ι) : ℕ :=
  (Module.finrank (ZMod 2) C.centralizerSymplectic -
    Module.finrank (ZMod 2) C.stabilizerSymplectic) / 2

theorem two_mul_numLogicalQubits (C : SubsystemCode ι) :
    2 * C.numLogicalQubits =
      Module.finrank (ZMod 2) C.centralizerSymplectic -
        Module.finrank (ZMod 2) C.stabilizerSymplectic := by
  obtain ⟨m, hm⟩ := C.even_finrank_centralizerSymplectic_sub_stabilizerSymplectic
  rw [numLogicalQubits, hm]
  omega

theorem numLogicalQubits_ofStabilizerCode (C : StabilizerCode ι) :
    (ofStabilizerCode C).numLogicalQubits = C.numLogicalQubits := by
  have h2 := (ofStabilizerCode C).two_mul_numLogicalQubits
  have hst : (ofStabilizerCode C).stabilizerSymplectic = C.symplecticSubspace := by
    rw [stabilizerSymplectic, gaugeSymplectic_ofStabilizerCode, centralizerSymplectic,
      gaugeSymplectic_ofStabilizerCode, inf_eq_left.mpr C.symplecticSubspace_le_orthogonal]
  have hcent : Module.finrank (ZMod 2) (ofStabilizerCode C).centralizerSymplectic =
      2 * Fintype.card ι - Module.finrank (ZMod 2) C.symplecticSubspace := by
    rw [centralizerSymplectic, gaugeSymplectic_ofStabilizerCode,
      PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin]
    have hV : Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) = 2 * Fintype.card ι := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Module.finrank_prod, Module.finrank_self]; omega
    rw [hV]
  have hle := C.finrank_symplecticSubspace_le_card
  rw [hst, hcent] at h2
  rw [StabilizerCode.numLogicalQubits_def]
  omega

/-- Symplectic quotient equality: `dim(G^\perp + G) - dim(G) = 2 * k`. -/
theorem two_mul_numLogicalQubits_eq_sup_sub (C : SubsystemCode ι) :
    2 * C.numLogicalQubits =
      Module.finrank (ZMod 2) ↥(C.centralizerSymplectic ⊔ C.gaugeSymplectic) -
        Module.finrank (ZMod 2) C.gaugeSymplectic := by
  rw [two_mul_numLogicalQubits]
  have h := Submodule.finrank_sup_add_finrank_inf_eq C.centralizerSymplectic C.gaugeSymplectic
  have hinf : C.centralizerSymplectic ⊓ C.gaugeSymplectic = C.stabilizerSymplectic := inf_comm _ _
  rw [hinf] at h
  have hle : Module.finrank (ZMod 2) C.stabilizerSymplectic ≤
      Module.finrank (ZMod 2) C.centralizerSymplectic :=
    Submodule.finrank_mono C.stabilizerSymplectic_le_centralizerSymplectic
  omega

/-- A bare logical operator: `L ∈ C.centralizer` with symplectic vector outside `C.gaugeSymplectic`
(i.e. $\mathcal{L}_{\mathrm{bare}} = \mathcal{N}(\mathcal{G}) \setminus \mathcal{G}$ mod phase). -/
def IsBareLogical (C : SubsystemCode ι) (L : PauliOp ι) : Prop :=
  L ∈ C.centralizer ∧ L.symplecticVec ∉ C.gaugeSymplectic

theorem isBareLogical_iff {C : SubsystemCode ι} {L : PauliOp ι} :
    C.IsBareLogical L ↔
      L.symplecticVec ∈ C.centralizerSymplectic ∧ L.symplecticVec ∉ C.gaugeSymplectic := by
  rw [IsBareLogical, mem_centralizer_iff_mem_centralizerSymplectic]

/-- A dressed logical operator: symplectic vector in $(G^\perp + G) \setminus G$
(i.e. $\mathcal{L} = \mathcal{N}(\mathcal{G}) \cdot \mathcal{G} \setminus \mathcal{G}$). -/
def IsDressedLogical (C : SubsystemCode ι) (L : PauliOp ι) : Prop :=
  L.symplecticVec ∈ C.centralizerSymplectic ⊔ C.gaugeSymplectic ∧
    L.symplecticVec ∉ C.gaugeSymplectic

theorem IsBareLogical.isDressedLogical {C : SubsystemCode ι} {L : PauliOp ι}
    (hL : C.IsBareLogical L) : C.IsDressedLogical L :=
  ⟨Submodule.mem_sup_left (mem_centralizer_iff_mem_centralizerSymplectic.mp hL.1), hL.2⟩

/-- Dressed logicals are products of bare logicals with gauge operators (mod phase). -/
theorem isDressedLogical_iff_exists_bare_mul_gauge {C : SubsystemCode ι} {L : PauliOp ι} :
    C.IsDressedLogical L ↔
      ∃ B g : PauliOp ι, C.IsBareLogical B ∧ g ∈ C.gauge ∧
        L.symplecticVec = (B * g).symplecticVec := by
  constructor
  · rintro ⟨hsup, hnot⟩
    obtain ⟨b, hb, gvec, hgvec, hsum⟩ := Submodule.mem_sup.mp hsup
    obtain ⟨g, hg, rfl⟩ := C.mem_gaugeSymplectic_iff.mp hgvec
    let B : PauliOp ι := ⟨0, fun q ↦ (b q).1, fun q ↦ (b q).2⟩
    have hBsymp : B.symplecticVec = b := by ext q <;> simp [B]
    refine ⟨B, g, ⟨mem_centralizer_iff_mem_centralizerSymplectic.mpr (hBsymp ▸ hb), ?_⟩, hg, ?_⟩
    · intro hBg
      apply hnot
      rw [← hsum]
      exact C.gaugeSymplectic.add_mem (hBsymp ▸ hBg) ⟨g, hg, rfl⟩
    · rw [PauliOp.symplecticVec_mul, hBsymp, hsum]
  · rintro ⟨B, g, hB, hg, hsymp⟩
    refine ⟨?_, ?_⟩
    · rw [hsymp, PauliOp.symplecticVec_mul]
      exact Submodule.add_mem_sup
        (mem_centralizer_iff_mem_centralizerSymplectic.mp hB.1) ⟨g, hg, rfl⟩
    · intro hmem
      rw [hsymp, PauliOp.symplecticVec_mul] at hmem
      have hBmem : B.symplecticVec ∈ C.gaugeSymplectic := by
        have := C.gaugeSymplectic.add_mem hmem ⟨g, hg, rfl⟩
        simpa [add_assoc, symp_add_self] using this
      exact hB.2 hBmem

theorem isDressedLogical_ofStabilizerCode_iff {C : StabilizerCode ι} {L : PauliOp ι} :
    (ofStabilizerCode C).IsDressedLogical L ↔ C.IsNontrivialLogical L := by
  have hle : C.symplecticSubspace ≤ PauliOp.symplecticBilin.orthogonal C.symplecticSubspace :=
    C.symplecticSubspace_le_orthogonal
  rw [IsDressedLogical, centralizerSymplectic, gaugeSymplectic_ofStabilizerCode,
    sup_eq_left.mpr hle, StabilizerCode.isNontrivialLogical_def,
    StabilizerCode.mem_centralizer_iff_mem_orthogonal]

theorem exists_isBareLogical_iff (C : SubsystemCode ι) :
    (∃ L, C.IsBareLogical L) ↔ 0 < C.numLogicalQubits := by
  have h2 := C.two_mul_numLogicalQubits
  have hle : C.stabilizerSymplectic ≤ C.centralizerSymplectic := inf_le_right
  constructor
  · rintro ⟨L, hLc, hLg⟩
    have hLcs := mem_centralizer_iff_mem_centralizerSymplectic.mp hLc
    have hlt : Module.finrank (ZMod 2) C.stabilizerSymplectic <
        Module.finrank (ZMod 2) C.centralizerSymplectic :=
      lt_of_le_of_ne (Submodule.finrank_mono hle) fun heq ↦
        hLg ((Submodule.eq_of_le_of_finrank_eq hle heq ▸ hLcs).1)
    omega
  · intro hk
    have hlt : Module.finrank (ZMod 2) C.stabilizerSymplectic <
        Module.finrank (ZMod 2) C.centralizerSymplectic := by omega
    have hnot : ¬ C.centralizerSymplectic ≤ C.stabilizerSymplectic :=
      fun h ↦ (not_le_of_gt hlt) (Submodule.finrank_mono h)
    obtain ⟨w, hw_c, hw_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    let L : PauliOp ι := ⟨0, fun q ↦ (w q).1, fun q ↦ (w q).2⟩
    have hLsymp : L.symplecticVec = w := by ext q <;> simp [L]
    refine ⟨L, mem_centralizer_iff_mem_centralizerSymplectic.mpr (hLsymp ▸ hw_c), ?_⟩
    intro hLg
    exact hw_not ⟨hLsymp ▸ hLg, hw_c⟩

theorem exists_isDressedLogical_iff (C : SubsystemCode ι) :
    (∃ L, C.IsDressedLogical L) ↔ 0 < C.numLogicalQubits := by
  constructor
  · rintro ⟨L, hL⟩
    obtain ⟨B, _, hB, _, _⟩ := isDressedLogical_iff_exists_bare_mul_gauge.mp hL
    exact C.exists_isBareLogical_iff.mp ⟨B, hB⟩
  · intro hk
    obtain ⟨B, hB⟩ := C.exists_isBareLogical_iff.mpr hk
    exact ⟨B, hB.isDressedLogical⟩

/-- Natural-valued dressed minimum distance of a subsystem code. -/
def minDist (C : SubsystemCode ι) : ℕ :=
  sInf {w : ℕ | ∃ L, C.IsDressedLogical L ∧ L.weight = w}

/-- Extended minimum distance valued in `ℕ∞`. -/
def minDistENat (C : SubsystemCode ι) : ℕ∞ :=
  ⨅ (L : PauliOp ι) (_ : C.IsDressedLogical L), (L.weight : ℕ∞)

theorem minDist_le_weight {C : SubsystemCode ι} {L : PauliOp ι}
    (hL : C.IsDressedLogical L) : C.minDist ≤ L.weight := Nat.sInf_le ⟨L, hL, rfl⟩

theorem exists_isDressedLogical_weight_eq_minDist {C : SubsystemCode ι}
    (hk : 0 < C.numLogicalQubits) : ∃ L, C.IsDressedLogical L ∧ L.weight = C.minDist := by
  obtain ⟨L₀, hL₀⟩ := C.exists_isDressedLogical_iff.mpr hk
  exact Nat.sInf_mem (s := {w : ℕ | ∃ L, C.IsDressedLogical L ∧ L.weight = w})
    ⟨L₀.weight, L₀, hL₀, rfl⟩

theorem minDist_pos {C : SubsystemCode ι} (hk : 0 < C.numLogicalQubits) : 0 < C.minDist := by
  obtain ⟨L, hL, hwt⟩ := C.exists_isDressedLogical_weight_eq_minDist hk
  rw [← hwt, Nat.pos_iff_ne_zero]
  intro h0
  rw [PauliOp.weight_eq_zero_iff_symplecticVec_eq_zero] at h0
  exact hL.2 (h0 ▸ C.gaugeSymplectic.zero_mem)

theorem le_minDist_iff {C : SubsystemCode ι} (hk : 0 < C.numLogicalQubits) {d : ℕ} :
    d ≤ C.minDist ↔ ∀ L, C.IsDressedLogical L → d ≤ L.weight := by
  refine ⟨fun hd L hL ↦ hd.trans (C.minDist_le_weight hL), fun hall ↦ ?_⟩
  obtain ⟨L, hL, hwt⟩ := C.exists_isDressedLogical_weight_eq_minDist hk
  exact hwt ▸ hall L hL

theorem minDist_eq_zero_of_numLogicalQubits_eq_zero {C : SubsystemCode ι}
    (hk : C.numLogicalQubits = 0) : C.minDist = 0 := by
  have hno : ¬ ∃ L, C.IsDressedLogical L := by rw [C.exists_isDressedLogical_iff]; omega
  have hempty : {w : ℕ | ∃ L, C.IsDressedLogical L ∧ L.weight = w} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨L, hL, _⟩ ↦ hno ⟨L, hL⟩
  rw [minDist, hempty, Nat.sInf_empty]

theorem minDist_ofStabilizerCode (C : StabilizerCode ι) :
    (ofStabilizerCode C).minDist = C.minDist := by
  rw [minDist, StabilizerCode.minDist_def]
  congr 1; ext w
  simp [isDressedLogical_ofStabilizerCode_iff]

/-! ### 4. Bravyi (2011) bare-correctability union lemma and dimension bound -/

/-- A region `M : Finset ι` is bare-correctable if no bare logical operator is supported on `M`. -/
def IsBareCorrectable (C : SubsystemCode ι) (M : Finset ι) : Prop :=
  ∀ L : PauliOp ι, C.IsBareLogical L → ¬ L.support ⊆ M

theorem isBareCorrectable_of_card_lt_minDist {C : SubsystemCode ι}
    {M : Finset ι} (hM : M.card < C.minDist) :
    C.IsBareCorrectable M := by
  intro L hL hsub
  have hle : C.minDist ≤ L.weight := C.minDist_le_weight hL.isDressedLogical
  have hcard : L.weight ≤ M.card := by
    rw [PauliOp.weight_def]; exact Finset.card_le_card hsub
  omega

/-- **Bravyi (2011) Subsystem Union Lemma**: pairwise disjoint bare-correctable regions separated
by gauge generators have bare-correctable union. -/
theorem isBareCorrectable_biUnion_of_generator_separated {α : Type*} {C : SubsystemCode ι}
    {R : α → Finset ι} {s : Finset α} {gen : Set (PauliOp ι)}
    (hcl : Subgroup.closure gen = C.gauge)
    (hcorr : ∀ a ∈ s, C.IsBareCorrectable (R a))
    (hdisj : (s : Set α).PairwiseDisjoint R)
    (hsep : ∀ g ∈ gen, ∀ a ∈ s, ∀ b ∈ s,
      (g.support ∩ R a).Nonempty → (g.support ∩ R b).Nonempty → a = b) :
    C.IsBareCorrectable (s.biUnion R) := by
  classical
  intro L hL hLsupp
  let La : α → PauliOp ι := fun a ↦
    ⟨0, fun q ↦ if q ∈ R a then L.xVec q else 0, fun q ↦ if q ∈ R a then L.zVec q else 0⟩
  have hLa_supp : ∀ a, (La a).support ⊆ R a := fun a q hq ↦ by
    rw [PauliOp.mem_support_iff] at hq
    by_contra hqa
    simp [La, hqa] at hq
  have hLa_cent : ∀ a ∈ s, La a ∈ C.centralizer := by
    intro a ha
    rw [centralizer, Subgroup.mem_centralizer_iff, ← hcl]
    have hsub : gen ⊆ (Subgroup.centralizer {La a} : Set (PauliOp ι)) := by
      intro g hg
      have hcomm : Commute g (La a) := by
        by_cases hga : (g.support ∩ R a).Nonempty
        · rw [PauliOp.commute_iff_symplecticInner_eq_zero]
          have hLcomm : PauliOp.symplecticInner g.symplecticVec L.symplecticVec = 0 := by
            rw [← PauliOp.commute_iff_symplecticInner_eq_zero, commute_iff_eq]
            exact Subgroup.mem_centralizer_iff.mp hL.1 g (hcl ▸ Subgroup.subset_closure hg)
          rw [← hLcomm, PauliOp.symplecticInner_def, PauliOp.symplecticInner_def]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hqg : q ∈ g.support
          · by_cases hqa : q ∈ R a
            · simp [La, hqa]
            · have hqu : q ∉ s.biUnion R := by
                rw [Finset.mem_biUnion]
                rintro ⟨b, hb, hqb⟩
                exact hqa (hsep g hg a ha b hb hga ⟨q, mem_inter.mpr ⟨hqg, hqb⟩⟩ ▸ hqb)
              have hqL : q ∉ L.support := fun h ↦ hqu (hLsupp h)
              rw [PauliOp.mem_support_iff] at hqL
              push Not at hqL
              simp [La, hqa, hqL.1, hqL.2]
          · rw [PauliOp.mem_support_iff] at hqg
            push Not at hqg
            simp [hqg.1, hqg.2]
        · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hga
          exact PauliOp.commute_of_disjoint_support (hga.mono_right (hLa_supp a))
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hcomm.symm.eq
    intro P hP
    exact (Subgroup.mem_centralizer_iff.mp ((Subgroup.closure_le _).mpr hsub hP) (La a) rfl).symm
  have hLa_mem : ∀ a ∈ s, (La a).symplecticVec ∈ C.gaugeSymplectic := fun a ha ↦ by
    by_contra hnot
    exact hcorr a ha (La a) ⟨hLa_cent a ha, hnot⟩ (hLa_supp a)
  have hsum_eq : L.symplecticVec = ∑ a ∈ s, (La a).symplecticVec := by
    funext q
    rw [Finset.sum_apply]
    by_cases hqu : q ∈ s.biUnion R
    · obtain ⟨a₀, ha₀, hqa₀⟩ := Finset.mem_biUnion.mp hqu
      rw [Finset.sum_eq_single a₀]
      · simp [La, hqa₀]
      · intro a ha hne
        have hqa : q ∉ R a := fun hqa ↦
          Finset.disjoint_left.mp (hdisj ha ha₀ hne) hqa hqa₀
        simp [La, hqa]
      · intro h; exact (h ha₀).elim
    · have hqL : q ∉ L.support := fun h ↦ hqu (hLsupp h)
      rw [PauliOp.mem_support_iff_symplecticVec_ne_zero, not_not] at hqL
      rw [hqL, eq_comm]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hqa : q ∉ R a := fun hqa ↦ hqu (Finset.mem_biUnion.mpr ⟨a, ha, hqa⟩)
      simp [La, hqa]
  exact hL.2 (hsum_eq ▸ C.gaugeSymplectic.sum_mem hLa_mem)

/-- **Bravyi (2011) Correctability Dimension Bound**: if `M` is bare-correctable for `C`, then
`C.numLogicalQubits ≤ Fintype.card ι - M.card`. -/
theorem numLogicalQubits_le_card_sub_of_isBareCorrectable {C : SubsystemCode ι} {M : Finset ι}
    (hM : C.IsBareCorrectable M) : C.numLogicalQubits ≤ Fintype.card ι - M.card := by
  let res : C.centralizerSymplectic →ₗ[ZMod 2] ({q : ι // q ∉ M} → ZMod 2 × ZMod 2) :=
    { toFun := fun v q ↦ v.1 q.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_le : (LinearMap.ker res).map C.centralizerSymplectic.subtype ≤
      C.stabilizerSymplectic := by
    rintro w ⟨v, hv, rfl⟩
    refine ⟨?_, v.2⟩
    by_contra hnot
    let L : PauliOp ι := ⟨0, fun q ↦ (v.1 q).1, fun q ↦ (v.1 q).2⟩
    have hLsymp : L.symplecticVec = v.1 := by ext q <;> simp [L]
    have hLbare : C.IsBareLogical L :=
      ⟨mem_centralizer_iff_mem_centralizerSymplectic.mpr (hLsymp ▸ v.2), hLsymp ▸ hnot⟩
    have hLsupp : L.support ⊆ M := fun q hq ↦ by
      rw [PauliOp.mem_support_iff_symplecticVec_ne_zero, hLsymp] at hq
      by_contra hqM
      have h0 : res v ⟨q, hqM⟩ = 0 := congrFun (LinearMap.mem_ker.mp hv) ⟨q, hqM⟩
      exact hq h0
    exact hM L hLbare hLsupp
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker res) ≤
      Module.finrank (ZMod 2) C.stabilizerSymplectic := by
    have heq := (Submodule.equivMapOfInjective C.centralizerSymplectic.subtype
      C.centralizerSymplectic.injective_subtype (LinearMap.ker res)).finrank_eq
    rw [heq]
    exact Submodule.finrank_mono hker_le
  have hrange_dim : Module.finrank (ZMod 2) (LinearMap.range res) ≤
      2 * (Fintype.card ι - M.card) := by
    have h1 := Submodule.finrank_le (LinearMap.range res)
    have h2 : Module.finrank (ZMod 2) ({q : ι // q ∉ M} → ZMod 2 × ZMod 2) =
        2 * Fintype.card {q : ι // q ∉ M} := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Module.finrank_prod, Module.finrank_self]; omega
    have h3 : Fintype.card {q : ι // q ∉ M} = Fintype.card ι - M.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker res
  have h2k := C.two_mul_numLogicalQubits
  omega

/-- Every subsystem code encodes at most `Fintype.card ι` logical qubits. -/
theorem numLogicalQubits_le_card (C : SubsystemCode ι) :
    C.numLogicalQubits ≤ Fintype.card ι := by
  have hempty : C.IsBareCorrectable ∅ := fun L hL hsub ↦ by
    have h0 : L.support = ∅ := Finset.subset_empty.mp hsub
    have hw : L.weight = 0 := by rw [PauliOp.weight_def, h0, Finset.card_empty]
    rw [PauliOp.weight_eq_zero_iff_symplecticVec_eq_zero] at hw
    exact hL.2 (hw ▸ C.gaugeSymplectic.zero_mem)
  simpa using C.numLogicalQubits_le_card_sub_of_isBareCorrectable hempty

/-! ### 5. Multi-block replication (disjoint direct sum) of subsystem codes -/

omit [Fintype ι] [DecidableEq ι] in
/-- Embed a Pauli operator `P : PauliOp ι` into block `b : B` of `B × ι`. -/
def embedBlock {B : Type*} [DecidableEq B] (b : B) (P : PauliOp ι) : PauliOp (B × ι) :=
  ⟨P.phase, fun p ↦ if p.1 = b then P.xVec p.2 else 0,
    fun p ↦ if p.1 = b then P.zVec p.2 else 0⟩

omit [Fintype ι] [DecidableEq ι] in
theorem symplecticVec_embedBlock {B : Type*} [DecidableEq B] (b : B) (P : PauliOp ι)
    (b' : B) (q : ι) :
    (embedBlock b P).symplecticVec (b', q) = if b' = b then P.symplecticVec q else 0 := by
  by_cases h : b' = b <;> simp [embedBlock, h]

omit [Fintype ι] [DecidableEq ι] in
/-- Restrict a Pauli operator on `B × ι` to block `b : B`. -/
def restrictBlock {B : Type*} (b : B) (P : PauliOp (B × ι)) : PauliOp ι :=
  ⟨0, fun q ↦ P.xVec (b, q), fun q ↦ P.zVec (b, q)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem symplecticVec_restrictBlock {B : Type*} (b : B) (P : PauliOp (B × ι)) (q : ι) :
    (restrictBlock b P).symplecticVec q = P.symplecticVec (b, q) := by
  simp [PauliOp.symplecticVec_apply, restrictBlock]

omit [DecidableEq ι] in
/-- Embedding into a single block preserves Pauli weight. -/
theorem weight_embedBlock {B : Type*} [Fintype B] [DecidableEq B] (b : B) (P : PauliOp ι) :
    (embedBlock b P).weight = P.weight := by
  rw [PauliOp.weight_def, PauliOp.weight_def]
  refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun q hq ↦ ⟨(b, q), ?_, rfl⟩)
  · rw [PauliOp.mem_support_iff_symplecticVec_ne_zero, symplecticVec_embedBlock] at hp
    by_cases hb : p.1 = b
    · simp only [hb, ↓reduceIte] at hp
      exact PauliOp.mem_support_iff_symplecticVec_ne_zero.mpr hp
    · simp only [hb, ↓reduceIte] at hp; exact (hp rfl).elim
  · rw [PauliOp.mem_support_iff_symplecticVec_ne_zero, symplecticVec_embedBlock] at hp₁ hp₂
    have h1 : p₁.1 = b := by by_contra hn; simp only [hn, ↓reduceIte] at hp₁; exact hp₁ rfl
    have h2 : p₂.1 = b := by by_contra hn; simp only [hn, ↓reduceIte] at hp₂; exact hp₂ rfl
    exact Prod.ext (h1.trans h2.symm) h
  · rw [PauliOp.mem_support_iff_symplecticVec_ne_zero, symplecticVec_embedBlock]
    simp only [↓reduceIte]
    exact PauliOp.mem_support_iff_symplecticVec_ne_zero.mp hq

omit [DecidableEq ι] in
/-- Support characterization of `embedBlock`. -/
theorem mem_support_embedBlock_iff {B : Type*} [Fintype B] [DecidableEq B]
    (b : B) (P : PauliOp ι) (p : B × ι) :
    p ∈ (embedBlock b P).support ↔ p.1 = b ∧ p.2 ∈ P.support := by
  rw [PauliOp.mem_support_iff_symplecticVec_ne_zero, symplecticVec_embedBlock,
    PauliOp.mem_support_iff_symplecticVec_ne_zero]
  by_cases h : p.1 = b
  · simp [h]
  · simp [h]

/-- Multi-block replication of a subsystem code `C` across `B` disjoint copies. -/
def replicate {B : Type*} [Fintype B] [DecidableEq B] (C : SubsystemCode ι) :
    SubsystemCode (B × ι) where
  gauge := Subgroup.closure {Q | ∃ b : B, ∃ P ∈ C.gauge, Q = embedBlock b P}

theorem mem_gaugeSymplectic_replicate_iff {B : Type*} [Fintype B] [DecidableEq B]
    {C : SubsystemCode ι} {v : B × ι → ZMod 2 × ZMod 2} :
    v ∈ (C.replicate (B := B)).gaugeSymplectic ↔
      ∀ b : B, (fun q ↦ v (b, q)) ∈ C.gaugeSymplectic := by
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine Subgroup.closure_induction
      (p := fun Q _ ↦ ∀ b : B, (fun q ↦ Q.symplecticVec (b, q)) ∈ C.gaugeSymplectic)
      ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨b₀, P, hP, rfl⟩ b
      by_cases h : b = b₀
      · subst h
        have heq : (fun q ↦ (embedBlock b P).symplecticVec (b, q)) = P.symplecticVec := by
          funext q; rw [symplecticVec_embedBlock]; simp
        rw [heq]; exact ⟨P, hP, rfl⟩
      · have heq : (fun q ↦ (embedBlock b₀ P).symplecticVec (b, q)) = 0 := by
          funext q; rw [symplecticVec_embedBlock]; simp [h]
        rw [heq]; exact C.gaugeSymplectic.zero_mem
    · intro b
      have heq : (fun q ↦ (1 : PauliOp (B × ι)).symplecticVec (b, q)) = 0 := by
        funext q; simp
      rw [heq]; exact C.gaugeSymplectic.zero_mem
    · intro P Q _ _ hP hQ b
      have heq : (fun q ↦ (P * Q).symplecticVec (b, q)) =
          (fun q ↦ P.symplecticVec (b, q)) + (fun q ↦ Q.symplecticVec (b, q)) := by
        funext q; simp
      rw [heq]; exact C.gaugeSymplectic.add_mem (hP b) (hQ b)
    · intro P _ hP b
      have heq : (fun q ↦ P⁻¹.symplecticVec (b, q)) = fun q ↦ P.symplecticVec (b, q) := by
        funext q; simp
      rw [heq]; exact hP b
  · intro hall
    have hblock : ∀ b : B, ∃ P ∈ C.gauge, P.symplecticVec = fun q ↦ v (b, q) :=
      fun b ↦ C.mem_gaugeSymplectic_iff.mp (hall b)
    choose P hPg hPs using hblock
    have hmem : ∀ s : Finset B, ∃ Q ∈ (C.replicate (B := B)).gauge,
        Q.symplecticVec = fun p ↦ if p.1 ∈ s then v p else 0 := by
      intro s
      induction s using Finset.induction with
      | empty => exact ⟨1, (C.replicate (B := B)).gauge.one_mem, by ext p <;> simp⟩
      | insert b t hbt ih =>
        obtain ⟨Q, hQg, hQs⟩ := ih
        refine ⟨embedBlock b (P b) * Q,
          (C.replicate (B := B)).gauge.mul_mem
            (Subgroup.subset_closure ⟨b, P b, hPg b, rfl⟩) hQg, ?_⟩
        funext ⟨b', q⟩
        rw [PauliOp.symplecticVec_mul, Pi.add_apply, symplecticVec_embedBlock, hQs]
        by_cases hb' : b' = b
        · subst hb'; simp only [↓reduceIte, hbt, add_zero, Finset.mem_insert_self]
          exact congrFun (hPs b') q
        · simp [hb']
    obtain ⟨Q, hQg, hQs⟩ := hmem Finset.univ
    exact ⟨Q, hQg, by simpa using hQs⟩

theorem mem_centralizerSymplectic_replicate_iff {B : Type*} [Fintype B] [DecidableEq B]
    {C : SubsystemCode ι} {v : B × ι → ZMod 2 × ZMod 2} :
    v ∈ (C.replicate (B := B)).centralizerSymplectic ↔
      ∀ b : B, (fun q ↦ v (b, q)) ∈ C.centralizerSymplectic := by
  simp only [centralizerSymplectic, LinearMap.BilinForm.mem_orthogonal_iff,
    PauliOp.symplecticBilin_apply]
  constructor
  · intro hv b u hu
    let w : B × ι → ZMod 2 × ZMod 2 := fun p ↦ if p.1 = b then u p.2 else 0
    have hw : w ∈ (C.replicate (B := B)).gaugeSymplectic := by
      rw [mem_gaugeSymplectic_replicate_iff]
      intro b'
      by_cases h : b' = b
      · subst h; simpa [w] using hu
      · have heq : (fun q ↦ w (b', q)) = 0 := by ext q <;> simp [w, h]
        rw [heq]; exact C.gaugeSymplectic.zero_mem
    have h0 := hv w hw
    rw [PauliOp.symplecticInner_def, Fintype.sum_prod_type] at h0
    rw [Finset.sum_eq_single b] at h0
    · simpa [w, PauliOp.symplecticInner_def] using h0
    · intro b' _ hne; simp [w, hne]
    · intro h; exact (h (mem_univ b)).elim
  · intro hall w hw
    rw [mem_gaugeSymplectic_replicate_iff] at hw
    rw [PauliOp.symplecticInner_def, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [← PauliOp.symplecticInner_def]
    exact hall b _ (hw b)

/-- Multi-block replication multiplies the number of logical qubits by `Fintype.card B`. -/
theorem numLogicalQubits_replicate {B : Type*} [Fintype B] [DecidableEq B] (C : SubsystemCode ι) :
    (C.replicate (B := B)).numLogicalQubits = Fintype.card B * C.numLogicalQubits := by
  let eC : (C.replicate (B := B)).centralizerSymplectic ≃ₗ[ZMod 2] (B → C.centralizerSymplectic) :=
    { toFun := fun v b ↦ ⟨fun q ↦ v.1 (b, q), mem_centralizerSymplectic_replicate_iff.mp v.2 b⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨fun p ↦ (f p.1).1 p.2,
        mem_centralizerSymplectic_replicate_iff.mpr fun b ↦ (f b).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eS : (C.replicate (B := B)).stabilizerSymplectic ≃ₗ[ZMod 2] (B → C.stabilizerSymplectic) :=
    { toFun := fun v b ↦ ⟨fun q ↦ v.1 (b, q),
        ⟨mem_gaugeSymplectic_replicate_iff.mp v.2.1 b,
          mem_centralizerSymplectic_replicate_iff.mp v.2.2 b⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨fun p ↦ (f p.1).1 p.2,
        ⟨mem_gaugeSymplectic_replicate_iff.mpr fun b ↦ (f b).2.1,
          mem_centralizerSymplectic_replicate_iff.mpr fun b ↦ (f b).2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hC : Module.finrank (ZMod 2) (C.replicate (B := B)).centralizerSymplectic =
      Fintype.card B * Module.finrank (ZMod 2) C.centralizerSymplectic := by
    rw [eC.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hS : Module.finrank (ZMod 2) (C.replicate (B := B)).stabilizerSymplectic =
      Fintype.card B * Module.finrank (ZMod 2) C.stabilizerSymplectic := by
    rw [eS.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h1 := (C.replicate (B := B)).two_mul_numLogicalQubits
  have h2 := C.two_mul_numLogicalQubits
  rw [hC, hS, ← Nat.mul_sub_left_distrib, ← h2] at h1
  have hmul : 2 * (C.replicate (B := B)).numLogicalQubits =
      2 * (Fintype.card B * C.numLogicalQubits) := by
    calc 2 * (C.replicate (B := B)).numLogicalQubits
      _ = Fintype.card B * (2 * C.numLogicalQubits) := h1
      _ = 2 * (Fintype.card B * C.numLogicalQubits) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul

/-- Multi-block replication preserves the dressed minimum distance when `B` is nonempty. -/
theorem minDist_replicate {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    (C : SubsystemCode ι) : (C.replicate (B := B)).minDist = C.minDist := by
  by_cases hk : C.numLogicalQubits = 0
  · have hkr : (C.replicate (B := B)).numLogicalQubits = 0 := by
      rw [numLogicalQubits_replicate, hk, mul_zero]
    rw [minDist_eq_zero_of_numLogicalQubits_eq_zero hkr,
      minDist_eq_zero_of_numLogicalQubits_eq_zero hk]
  · have hkpos : 0 < C.numLogicalQubits := Nat.pos_of_ne_zero hk
    have hkrpos : 0 < (C.replicate (B := B)).numLogicalQubits := by
      rw [numLogicalQubits_replicate]; exact Nat.mul_pos Fintype.card_pos hkpos
    refine le_antisymm ?_ ?_
    · obtain ⟨L, hL, hwt⟩ := C.exists_isDressedLogical_weight_eq_minDist hkpos
      obtain ⟨b₀⟩ := ‹Nonempty B›
      obtain ⟨B₀, g₀, hB₀, hg₀, hsymp⟩ := isDressedLogical_iff_exists_bare_mul_gauge.mp hL
      have hLemb : (C.replicate (B := B)).IsDressedLogical (embedBlock b₀ L) := by
        rw [isDressedLogical_iff_exists_bare_mul_gauge]
        refine ⟨embedBlock b₀ B₀, embedBlock b₀ g₀, ?_,
          Subgroup.subset_closure ⟨b₀, g₀, hg₀, rfl⟩, ?_⟩
        · rw [isBareLogical_iff, mem_centralizerSymplectic_replicate_iff,
            mem_gaugeSymplectic_replicate_iff]
          refine ⟨fun b ↦ ?_, fun hall ↦ ?_⟩
          · by_cases h : b = b₀
            · subst h
              have heq : (fun q ↦ (embedBlock b B₀).symplecticVec (b, q)) = B₀.symplecticVec := by
                funext q; rw [symplecticVec_embedBlock]; simp
              rw [heq]; exact (isBareLogical_iff.mp hB₀).1
            · have heq : (fun q ↦ (embedBlock b₀ B₀).symplecticVec (b, q)) = 0 := by
                funext q; rw [symplecticVec_embedBlock]; simp [h]
              rw [heq]; exact C.centralizerSymplectic.zero_mem
          · have hb₀ := hall b₀
            have heq : (fun q ↦ (embedBlock b₀ B₀).symplecticVec (b₀, q)) = B₀.symplecticVec := by
              funext q; rw [symplecticVec_embedBlock]; simp
            rw [heq] at hb₀
            exact (isBareLogical_iff.mp hB₀).2 hb₀
        · funext ⟨b, q⟩
          rw [PauliOp.symplecticVec_mul, Pi.add_apply, symplecticVec_embedBlock,
            symplecticVec_embedBlock, symplecticVec_embedBlock]
          by_cases h : b = b₀
          · subst h; simp only [↓reduceIte]
            have hq := congrFun hsymp q
            rwa [PauliOp.symplecticVec_mul, Pi.add_apply] at hq
          · simp [h]
      calc (C.replicate (B := B)).minDist
        _ ≤ (embedBlock b₀ L).weight := (C.replicate (B := B)).minDist_le_weight hLemb
        _ = C.minDist := (weight_embedBlock b₀ L).trans hwt
    · rw [le_minDist_iff hkrpos]
      intro L hL
      obtain ⟨B₀, g₀, hB₀, hg₀, hsymp⟩ := isDressedLogical_iff_exists_bare_mul_gauge.mp hL
      have hnot : ¬ ∀ b : B, (fun q ↦ L.symplecticVec (b, q)) ∈ C.gaugeSymplectic :=
        fun hall ↦ hL.2 (mem_gaugeSymplectic_replicate_iff.mpr hall)
      push Not at hnot
      obtain ⟨b₀, hb₀⟩ := hnot
      have hLb₀ : C.IsDressedLogical (restrictBlock b₀ L) := by
        rw [isDressedLogical_iff_exists_bare_mul_gauge]
        have hg_b₀ : (fun q ↦ g₀.symplecticVec (b₀, q)) ∈ C.gaugeSymplectic :=
          mem_gaugeSymplectic_replicate_iff.mp ⟨g₀, hg₀, rfl⟩ b₀
        obtain ⟨gb, hgb, hgb_eq⟩ := C.mem_gaugeSymplectic_iff.mp hg_b₀
        have hB₀_eq : (restrictBlock b₀ B₀).symplecticVec = fun q ↦ B₀.symplecticVec (b₀, q) := by
          funext q; exact symplecticVec_restrictBlock b₀ B₀ q
        refine ⟨restrictBlock b₀ B₀, gb, ?_, hgb, ?_⟩
        · rw [isBareLogical_iff, hB₀_eq]
          refine ⟨mem_centralizerSymplectic_replicate_iff.mp (isBareLogical_iff.mp hB₀).1 b₀, ?_⟩
          intro hBm
          apply hb₀
          have hL_eq : (fun q ↦ L.symplecticVec (b₀, q)) =
              (fun q ↦ B₀.symplecticVec (b₀, q)) + gb.symplecticVec := by
            funext q
            have hq := congrFun hsymp (b₀, q)
            rw [PauliOp.symplecticVec_mul, Pi.add_apply] at hq
            rw [Pi.add_apply, hq, hgb_eq]
          rw [hL_eq]
          exact C.gaugeSymplectic.add_mem hBm ⟨gb, hgb, rfl⟩
        · funext q
          rw [PauliOp.symplecticVec_mul, Pi.add_apply, symplecticVec_restrictBlock,
            symplecticVec_restrictBlock, hgb_eq]
          have hq := congrFun hsymp (b₀, q)
          rwa [PauliOp.symplecticVec_mul, Pi.add_apply] at hq
      have hw_le : (restrictBlock b₀ L).weight ≤ L.weight := by
        rw [PauliOp.weight_def, PauliOp.weight_def]
        refine Finset.card_le_card_of_injOn (fun q ↦ (b₀, q)) (fun q hq ↦ ?_)
          (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
        rw [Finset.mem_coe, PauliOp.mem_support_iff_symplecticVec_ne_zero] at hq ⊢
        rwa [symplecticVec_restrictBlock] at hq
      exact (C.minDist_le_weight hLb₀).trans hw_le

end SubsystemCode

/-! ### 6. Check-presented stabilizer and subsystem codes and graph locality -/

/-- A stabilizer code together with an explicit finite family of commuting check generators. -/
@[ext]
structure PresentedStabilizerCode (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] where
  /-- Stabilizer check generators indexed by `κ`. -/
  check : κ → PauliOp ι
  /-- All check generators pairwise commute. -/
  comm_check : ∀ s₁ s₂, Commute (check s₁) (check s₂)
  /-- The generated stabilizer subgroup does not contain `-I`. -/
  negOne_notMem : PauliOp.negOne ∉ Subgroup.closure (Set.range check)

namespace PresentedStabilizerCode

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Underlying `StabilizerCode ι` generated by the checks of `C`. -/
def toStabilizerCode (C : PresentedStabilizerCode ι κ) : StabilizerCode ι where
  stabilizer := Subgroup.closure (Set.range C.check)
  comm_stabilizer := by
    intro P Q hP hQ
    have hmem : ∀ X ∈ Subgroup.closure (Set.range C.check),
        ∀ s, Commute X (C.check s) := fun X hX s ↦ by
      refine Subgroup.closure_induction
        (p := fun X _ ↦ Commute X (C.check s)) ?_ ?_ ?_ ?_ hX
      · rintro _ ⟨s', rfl⟩; exact C.comm_check s' s
      · exact Commute.one_left _
      · intro a b _ _ ha hb; exact ha.mul_left hb
      · intro a _ ha; exact ha.inv_left
    refine Subgroup.closure_induction
      (p := fun Q _ ↦ Commute P Q) ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨s, rfl⟩; exact hmem P hP s
    · exact Commute.one_right _
    · intro a b _ _ ha hb; exact ha.mul_right hb
    · intro a _ ha; exact ha.inv_right
  negOne_notMem := C.negOne_notMem

/-- Symplectic subspace of `C.toStabilizerCode` equals the `ZMod 2`-span of check vectors. -/
theorem symplecticSubspace_eq_span (C : PresentedStabilizerCode ι κ) :
    C.toStabilizerCode.symplecticSubspace =
      Submodule.span (ZMod 2) (Set.range fun s ↦ (C.check s).symplecticVec) := by
  refine le_antisymm ?_ ?_
  · intro v hv
    obtain ⟨P, hP, rfl⟩ := C.toStabilizerCode.mem_symplecticSubspace_iff.mp hv
    refine Subgroup.closure_induction
      (p := fun P _ ↦ P.symplecticVec ∈
        Submodule.span (ZMod 2) (Set.range fun s ↦ (C.check s).symplecticVec))
      ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨s, rfl⟩; exact Submodule.subset_span ⟨s, rfl⟩
    · rw [PauliOp.symplecticVec_one]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [PauliOp.symplecticVec_mul]; exact Submodule.add_mem _ ha hb
    · intro a _ ha; rw [PauliOp.symplecticVec_inv]; exact ha
  · rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact C.toStabilizerCode.mem_symplecticSubspace_iff.mpr
      ⟨C.check s, Subgroup.subset_closure ⟨s, rfl⟩, rfl⟩

/-- Single-qubit Pauli type of check `s` on qubit `q` (`none` if `q ∉ (C.check s).support`). -/
def pauliAt (C : PresentedStabilizerCode ι κ) (q : ι) (s : κ) : Option NonTrivPauli :=
  NonTrivPauli.ofSymp ((C.check s).symplecticVec q)

theorem pauliAt_eq_none_iff {C : PresentedStabilizerCode ι κ} {q : ι} {s : κ} :
    C.pauliAt q s = none ↔ q ∉ (C.check s).support := by
  rw [pauliAt, NonTrivPauli.ofSymp_eq_none_iff, PauliOp.mem_support_iff_symplecticVec_ne_zero,
    not_not]

theorem pauliAt_eq_none_iff_symplecticVec_eq_zero {C : PresentedStabilizerCode ι κ} {q : ι}
    {s : κ} : C.pauliAt q s = none ↔ (C.check s).symplecticVec q = 0 := by
  rw [pauliAt, NonTrivPauli.ofSymp_eq_none_iff]

theorem pauliAt_eq_some_iff {C : PresentedStabilizerCode ι κ} {q : ι} {s : κ} {p : NonTrivPauli} :
    C.pauliAt q s = some p ↔ (C.check s).symplecticVec q = p.toSymp := by
  rw [pauliAt, NonTrivPauli.ofSymp_eq_some_iff]

theorem pauliAt_isSome_iff {C : PresentedStabilizerCode ι κ} {q : ι} {s : κ} :
    (C.pauliAt q s).isSome ↔ q ∈ (C.check s).support := by
  rw [Option.isSome_iff_ne_none, ne_eq, pauliAt_eq_none_iff, not_not]

/-- Number of checks acting non-trivially on qubit `q`. -/
def qubitDegree (C : PresentedStabilizerCode ι κ) (q : ι) : ℕ :=
  (Finset.univ.filter fun s : κ ↦ q ∈ (C.check s).support).card

theorem qubitDegree_eq (C : PresentedStabilizerCode ι κ) (q : ι) :
    C.qubitDegree q = (Finset.univ.filter fun s : κ ↦ q ∈ (C.check s).support).card := by rfl

/-- `C` has maximum check weight at most `ω`. -/
def HasMaxWeight (C : PresentedStabilizerCode ι κ) (ω : ℕ) : Prop :=
  ∀ s : κ, (C.check s).weight ≤ ω

theorem hasMaxWeight_iff {C : PresentedStabilizerCode ι κ} {ω : ℕ} :
    C.HasMaxWeight ω ↔ ∀ s : κ, (C.check s).weight ≤ ω := Iff.rfl

theorem HasMaxWeight.weight_le {C : PresentedStabilizerCode ι κ} {ω : ℕ}
    (h : C.HasMaxWeight ω) (s : κ) : (C.check s).weight ≤ ω := h s

/-- `C` has maximum qubit degree at most `δ`. -/
def HasMaxDegree (C : PresentedStabilizerCode ι κ) (δ : ℕ) : Prop :=
  ∀ q : ι, C.qubitDegree q ≤ δ

theorem hasMaxDegree_iff {C : PresentedStabilizerCode ι κ} {δ : ℕ} :
    C.HasMaxDegree δ ↔ ∀ q : ι, C.qubitDegree q ≤ δ := Iff.rfl

theorem HasMaxDegree.degree_le {C : PresentedStabilizerCode ι κ} {δ : ℕ}
    (h : C.HasMaxDegree δ) (q : ι) : C.qubitDegree q ≤ δ := h q

/-- Number of checks of `C` acting with Pauli `p` on qubit `q`. -/
def qubitPauliDegree (C : PresentedStabilizerCode ι κ) (q : ι) (p : NonTrivPauli) : ℕ :=
  (Finset.univ.filter fun s : κ ↦ C.pauliAt q s = some p).card

theorem qubitPauliDegree_eq (C : PresentedStabilizerCode ι κ) (q : ι) (p : NonTrivPauli) :
    C.qubitPauliDegree q p =
      (Finset.univ.filter fun s : κ ↦ C.pauliAt q s = some p).card := by rfl

theorem sum_qubitPauliDegree (C : PresentedStabilizerCode ι κ) (q : ι) :
    ∑ p : NonTrivPauli, C.qubitPauliDegree q p = C.qubitDegree q := by
  classical
  rw [qubitDegree]
  have hpart : (Finset.univ.filter fun s : κ ↦ q ∈ (C.check s).support) =
      Finset.univ.biUnion fun p : NonTrivPauli ↦
        Finset.univ.filter fun s : κ ↦ C.pauliAt q s = some p := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      ← pauliAt_isSome_iff, Option.isSome_iff_exists]
  rw [hpart, Finset.card_biUnion]
  · rfl
  · intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    exact hne (Option.some.inj (hs₁.symm.trans hs₂))

theorem sum_check_weight_eq_sum_qubitDegree (C : PresentedStabilizerCode ι κ) :
    ∑ s : κ, (C.check s).weight = ∑ q : ι, C.qubitDegree q := by
  simp_rw [PauliOp.weight_def, qubitDegree, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_filter]
  congr 1; ext q; simp

/-- Every presented stabilizer code with max degree `δ` and no identity checks has at most
`δ * |ι|` checks. -/
theorem card_checks_le_of_no_empty_checks {C : PresentedStabilizerCode ι κ} {δ : ℕ}
    (hδ : C.HasMaxDegree δ) (hne : ∀ s : κ, (C.check s).support.Nonempty) :
    Fintype.card κ ≤ δ * Fintype.card ι := by
  calc Fintype.card κ
    _ = ∑ _s : κ, 1 := by simp
    _ ≤ ∑ s : κ, (C.check s).weight :=
        Finset.sum_le_sum fun s _ ↦ by rw [PauliOp.weight_def]; exact Finset.card_pos.mpr (hne s)
    _ = ∑ q : ι, C.qubitDegree q := C.sum_check_weight_eq_sum_qubitDegree
    _ ≤ ∑ _q : ι, δ := Finset.sum_le_sum fun q _ ↦ hδ q
    _ = δ * Fintype.card ι := by simp [mul_comm]

end PresentedStabilizerCode

/-- A subsystem code presented by an explicit finite family of gauge check generators. -/
@[ext]
structure PresentedSubsystemCode (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] where
  /-- Gauge check generators indexed by `κ`. -/
  check : κ → PauliOp ι

namespace PresentedSubsystemCode

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Underlying `SubsystemCode ι` generated by the gauge checks of `C`. -/
def toSubsystemCode (C : PresentedSubsystemCode ι κ) : SubsystemCode ι where
  gauge := Subgroup.closure (Set.range C.check)

@[simp] theorem gauge_toSubsystemCode (C : PresentedSubsystemCode ι κ) :
    C.toSubsystemCode.gauge = Subgroup.closure (Set.range C.check) := by rfl

/-- `C` has maximum check weight at most `ω`. -/
def HasMaxWeight (C : PresentedSubsystemCode ι κ) (ω : ℕ) : Prop :=
  ∀ s : κ, (C.check s).weight ≤ ω

theorem hasMaxWeight_iff {C : PresentedSubsystemCode ι κ} {ω : ℕ} :
    C.HasMaxWeight ω ↔ ∀ s : κ, (C.check s).weight ≤ ω := Iff.rfl

theorem HasMaxWeight.weight_le {C : PresentedSubsystemCode ι κ} {ω : ℕ}
    (h : C.HasMaxWeight ω) (s : κ) : (C.check s).weight ≤ ω := h s

/-- Multi-qubit degree of qubit `q`: number of checks of weight `≥ 2` acting on `q`
(single-qubit gauge checks are excluded per Baspin–Williamson, Section 1.1 & Section 2.5). -/
def multiQubitDegree (C : PresentedSubsystemCode ι κ) (q : ι) : ℕ :=
  (Finset.univ.filter fun s : κ ↦ q ∈ (C.check s).support ∧ 2 ≤ (C.check s).weight).card

theorem multiQubitDegree_eq (C : PresentedSubsystemCode ι κ) (q : ι) :
    C.multiQubitDegree q =
      (Finset.univ.filter fun s : κ ↦ q ∈ (C.check s).support ∧ 2 ≤ (C.check s).weight).card := by
  rfl

/-- `C` has maximum multi-qubit degree at most `δ`. -/
def HasMaxMultiQubitDegree (C : PresentedSubsystemCode ι κ) (δ : ℕ) : Prop :=
  ∀ q : ι, C.multiQubitDegree q ≤ δ

theorem hasMaxMultiQubitDegree_iff {C : PresentedSubsystemCode ι κ} {δ : ℕ} :
    C.HasMaxMultiQubitDegree δ ↔ ∀ q : ι, C.multiQubitDegree q ≤ δ := Iff.rfl

theorem HasMaxMultiQubitDegree.degree_le {C : PresentedSubsystemCode ι κ} {δ : ℕ}
    (h : C.HasMaxMultiQubitDegree δ) (q : ι) : C.multiQubitDegree q ≤ δ := h q

/-- A presented subsystem code is local on a connectivity graph `G` with vertex density at most `ρ`
if at most `ρ` qubits occupy each vertex of `G` and every gauge check acts only on qubits located
at the same vertex or at adjacent vertices of `G`. -/
def IsLocalOnGraph {V : Type*} [DecidableEq V] (C : PresentedSubsystemCode ι κ)
    (G : SimpleGraph V) (loc : ι → V) (ρ : ℕ) : Prop :=
  (∀ v : V, (Finset.univ.filter fun q : ι ↦ loc q = v).card ≤ ρ) ∧
  (∀ s : κ, ∀ q₁ ∈ (C.check s).support, ∀ q₂ ∈ (C.check s).support,
    loc q₁ = loc q₂ ∨ G.Adj (loc q₁) (loc q₂))

theorem isLocalOnGraph_iff {V : Type*} [DecidableEq V] {C : PresentedSubsystemCode ι κ}
    {G : SimpleGraph V} {loc : ι → V} {ρ : ℕ} :
    C.IsLocalOnGraph G loc ρ ↔
      (∀ v : V, (Finset.univ.filter fun q : ι ↦ loc q = v).card ≤ ρ) ∧
      (∀ s : κ, ∀ q₁ ∈ (C.check s).support, ∀ q₂ ∈ (C.check s).support,
        loc q₁ = loc q₂ ∨ G.Adj (loc q₁) (loc q₂)) := Iff.rfl

theorem IsLocalOnGraph.card_le {V : Type*} [DecidableEq V] {C : PresentedSubsystemCode ι κ}
    {G : SimpleGraph V} {loc : ι → V} {ρ : ℕ} (h : C.IsLocalOnGraph G loc ρ) (v : V) :
    (Finset.univ.filter fun q : ι ↦ loc q = v).card ≤ ρ := h.1 v

theorem IsLocalOnGraph.adj_of_mem_support {V : Type*} [DecidableEq V]
    {C : PresentedSubsystemCode ι κ} {G : SimpleGraph V} {loc : ι → V} {ρ : ℕ}
    (h : C.IsLocalOnGraph G loc ρ) (s : κ) {q₁ q₂ : ι}
    (hq₁ : q₁ ∈ (C.check s).support) (hq₂ : q₂ ∈ (C.check s).support) :
    loc q₁ = loc q₂ ∨ G.Adj (loc q₁) (loc q₂) := h.2 s q₁ hq₁ q₂ hq₂

/-- Multi-block replication of a presented subsystem code across `B` disjoint copies. -/
def replicate {B : Type*} [Fintype B] [DecidableEq B]
    (C : PresentedSubsystemCode ι κ) : PresentedSubsystemCode (B × ι) (B × κ) where
  check p := SubsystemCode.embedBlock p.1 (C.check p.2)

/-- Checks of `C.replicate` are single-block embeddings of the checks of `C`. -/
theorem check_replicate {B : Type*} [Fintype B] [DecidableEq B]
    (C : PresentedSubsystemCode ι κ) (p : B × κ) :
    (C.replicate (B := B)).check p = SubsystemCode.embedBlock p.1 (C.check p.2) := by rfl

theorem toSubsystemCode_replicate {B : Type*} [Fintype B] [DecidableEq B]
    (C : PresentedSubsystemCode ι κ) :
    (C.replicate (B := B)).toSubsystemCode = C.toSubsystemCode.replicate (B := B) := by
  ext Q
  simp only [toSubsystemCode, SubsystemCode.replicate, replicate]
  suffices h :
      Subgroup.closure (Set.range fun p : B × κ ↦ SubsystemCode.embedBlock p.1 (C.check p.2)) =
      Subgroup.closure {Q | ∃ b : B, ∃ P ∈ Subgroup.closure (Set.range C.check),
        Q = SubsystemCode.embedBlock b P} by
    rw [h]
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro _ ⟨⟨b, s⟩, rfl⟩
    exact Subgroup.subset_closure ⟨b, C.check s, Subgroup.subset_closure ⟨s, rfl⟩, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨b, P, hP, rfl⟩
    refine Subgroup.closure_induction
      (p := fun P _ ↦ SubsystemCode.embedBlock b P ∈
        Subgroup.closure (Set.range fun p : B × κ ↦ SubsystemCode.embedBlock p.1 (C.check p.2)))
      ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨s, rfl⟩
      exact Subgroup.subset_closure ⟨(b, s), rfl⟩
    · have h1 : SubsystemCode.embedBlock b (1 : PauliOp ι) = 1 := by
        ext <;> simp [SubsystemCode.embedBlock]
      rw [h1]; exact Subgroup.one_mem _
    · intro P₁ P₂ _ _ h1 h2
      have hmul : SubsystemCode.embedBlock b (P₁ * P₂) =
          SubsystemCode.embedBlock b P₁ * SubsystemCode.embedBlock b P₂ := by
        ext p
        · simp only [SubsystemCode.embedBlock, PauliOp.phase_mul, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hne; simp [hne]
          · intro h; exact (h (mem_univ b)).elim
        · by_cases hb : p.1 = b <;> simp [SubsystemCode.embedBlock, hb]
        · by_cases hb : p.1 = b <;> simp [SubsystemCode.embedBlock, hb]
      rw [hmul]; exact Subgroup.mul_mem _ h1 h2
    · intro P _ hP
      have hinv : SubsystemCode.embedBlock b P⁻¹ = (SubsystemCode.embedBlock b P)⁻¹ := by
        ext p
        · simp only [SubsystemCode.embedBlock, PauliOp.phase_inv, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hne; simp [hne]
          · intro h; exact (h (mem_univ b)).elim
        · by_cases hb : p.1 = b <;> simp [SubsystemCode.embedBlock, hb]
        · by_cases hb : p.1 = b <;> simp [SubsystemCode.embedBlock, hb]
      rw [hinv]; exact Subgroup.inv_mem _ hP

theorem hasMaxWeight_replicate {B : Type*} [Fintype B] [DecidableEq B]
    {C : PresentedSubsystemCode ι κ} {ω : ℕ} (hω : C.HasMaxWeight ω) :
    (C.replicate (B := B)).HasMaxWeight ω := by
  rintro ⟨b, s⟩
  change (SubsystemCode.embedBlock b (C.check s)).weight ≤ ω
  rw [SubsystemCode.weight_embedBlock]
  exact hω s

theorem hasMaxMultiQubitDegree_replicate {B : Type*} [Fintype B] [DecidableEq B]
    {C : PresentedSubsystemCode ι κ} {δ : ℕ} (hδ : C.HasMaxMultiQubitDegree δ) :
    (C.replicate (B := B)).HasMaxMultiQubitDegree δ := by
  rintro ⟨b, q⟩
  have hle : (C.replicate (B := B)).multiQubitDegree (b, q) ≤ C.multiQubitDegree q := by
    rw [multiQubitDegree, multiQubitDegree]
    refine Finset.card_le_card_of_injOn (fun p ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      have hp1 : (b, q) ∈ (SubsystemCode.embedBlock p.1 (C.check p.2)).support := hp.2.1
      have hp2 : 2 ≤ (SubsystemCode.embedBlock p.1 (C.check p.2)).weight := hp.2.2
      have hpb : p.1 = b := by
        by_contra hne
        have hsup := PauliOp.mem_support_iff_symplecticVec_ne_zero.mp hp1
        rw [SubsystemCode.symplecticVec_embedBlock] at hsup
        simp only [Ne.symm hne, ↓reduceIte] at hsup
        exact hsup rfl
      subst hpb
      have hqsup : q ∈ (C.check p.2).support := by
        have hsup := PauliOp.mem_support_iff_symplecticVec_ne_zero.mp hp1
        rw [SubsystemCode.symplecticVec_embedBlock] at hsup
        simp only [↓reduceIte] at hsup
        exact PauliOp.mem_support_iff_symplecticVec_ne_zero.mpr hsup
      rw [SubsystemCode.weight_embedBlock] at hp2
      exact ⟨Finset.mem_univ _, hqsup, hp2⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have h1 : p₁.1 = b := by
        by_contra hne
        have hsup := PauliOp.mem_support_iff_symplecticVec_ne_zero.mp hp₁.2.1
        change (SubsystemCode.embedBlock p₁.1 (C.check p₁.2)).symplecticVec (b, q) ≠ 0 at hsup
        rw [SubsystemCode.symplecticVec_embedBlock] at hsup
        simp only [Ne.symm hne, ↓reduceIte] at hsup
        exact hsup rfl
      have h2 : p₂.1 = b := by
        by_contra hne
        have hsup := PauliOp.mem_support_iff_symplecticVec_ne_zero.mp hp₂.2.1
        change (SubsystemCode.embedBlock p₂.1 (C.check p₂.2)).symplecticVec (b, q) ≠ 0 at hsup
        rw [SubsystemCode.symplecticVec_embedBlock] at hsup
        simp only [Ne.symm hne, ↓reduceIte] at hsup
        exact hsup rfl
      exact Prod.ext (h1.trans h2.symm) h
  exact hle.trans (hδ q)

end PresentedSubsystemCode

end Papers.arxiv_2410_10194
