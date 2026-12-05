module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Generalizations of
   quantum-Wajsberg algebras", arXiv:2401.04140, https://arxiv.org/abs/2401.04140. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_04140/README.md.
-/

public import Papers.arxiv_2401_04140.Generalizations
public import PaperLib.Logic.QuantumAlgebra.WajsbergEquivalence

/-!
# Commutative Generalizations of Quantum-Wajsberg Algebras

This module formalizes Section 4 (`\ref{cgqw-10}`–`\ref{cgqw-60}`) of Lavinia Corina Ciungu,
*Generalizations of quantum-Wajsberg algebras* (`arXiv:2401.04140`):

- Coincidence of join-commutative (`BEAlgebra.IsSupComm`) pre-Wajsberg, implicative-orthomodular,
  and meta-Wajsberg algebras with Wajsberg algebras (`WajsbergAlgebra`), lifting
  `WajsbergAlgebra.equivSupCommQuantumWajsbergAlgebra`.
- Coincidence of $\le_Q$ and the Wajsberg order $\le$ in any Wajsberg algebra
  (`Lemma \ref{cgqw-10}`).
- The ten basic meet/join/implication identities of Wajsberg algebras (`Proposition \ref{cgqw-20}`).
- Canonical embeddings of every Wajsberg algebra into implicative-orthomodular, pre-Wajsberg, and
  meta-Wajsberg algebras (`Proposition \ref{cgqw-30}`).
- Necessary and sufficient conditions for a pre-Wajsberg algebra (`Theorem \ref{cgqw-40}`,
  `Corollary \ref{cgqw-40-10}`), a quantum-Wajsberg algebra (`Corollary \ref{cgqw-40-20}`), an
  implicative-orthomodular algebra (`Theorem \ref{cgqw-50}`), or a meta-Wajsberg algebra
  (`Proposition \ref{cgqw-60}`) to be a Wajsberg algebra.

## Formalization Notes

None.
-/

@[expose] public section

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumWajsbergAlgebra

namespace Papers.arxiv_2401_04140

section CommutativeSection

/-- Section 4 (introductory consequence): every join-commutative (`BEAlgebra.IsSupComm`)
involutive BE algebra induces a `WajsbergAlgebra` with implication `BEAlgebra.imp`, negation
`BoundedBEAlgebra.bCompl`, and unit `1`. -/
@[instance_reducible]
def InvolutiveBEAlgebra.toWajsbergAlgebraOfIsSupComm {X : Type*} [A : InvolutiveBEAlgebra X]
    (h : IsSupComm X) : WajsbergAlgebra X :=
  @BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm X A.toBoundedBEAlgebra h

/-- Helper: in a join-commutative involutive BE algebra, $\Cap$ is commutative:
$x \Cap y = y \Cap x$. -/
lemma cap_comm_of_isSupComm {X : Type*} [InvolutiveBEAlgebra X] (h : IsSupComm X) (x y : X) :
    cap x y = cap y x := by
  rw [cap_eq_bCompl_cup_bCompl, cap_eq_bCompl_cup_bCompl,
    (isSupComm_iff.mp h) (bCompl x) (bCompl y)]

/-- `Proposition \ref{cgqw-30}`: every Wajsberg algebra is canonically an
implicative-orthomodular algebra. -/
@[instance_reducible]
def WajsbergAlgebra.toImplicativeOrthomodularAlgebra (X : Type*) [WajsbergAlgebra X] :
    ImplicativeOrthomodularAlgebra X :=
  QuantumWajsbergAlgebra.toImplicativeOrthomodularAlgebra
    (WajsbergAlgebra.toQuantumWajsbergAlgebra X)

/-- `Proposition \ref{cgqw-30}`: every Wajsberg algebra is canonically a pre-Wajsberg algebra. -/
@[instance_reducible]
def WajsbergAlgebra.toPreWajsbergAlgebra (X : Type*) [WajsbergAlgebra X] :
    PreWajsbergAlgebra X :=
  QuantumWajsbergAlgebra.toPreWajsbergAlgebra
    (WajsbergAlgebra.toQuantumWajsbergAlgebra X)

/-- `Proposition \ref{cgqw-30}`: every Wajsberg algebra is canonically a meta-Wajsberg algebra. -/
@[instance_reducible]
def WajsbergAlgebra.toMetaWajsbergAlgebra (X : Type*) [WajsbergAlgebra X] :
    MetaWajsbergAlgebra X :=
  QuantumWajsbergAlgebra.toMetaWajsbergAlgebra
    (WajsbergAlgebra.toQuantumWajsbergAlgebra X)

/-- Bundled definitional equivalence between Wajsberg algebra structures on `X` and
join-commutative pre-Wajsberg algebra structures on `X`. -/
def WajsbergAlgebra.equivSupCommPreWajsbergAlgebra (X : Type*) :
    WajsbergAlgebra X ≃
      { A : PreWajsbergAlgebra X // @IsSupComm X A.toBEAlgebra } where
  toFun W :=
    ⟨@WajsbergAlgebra.toPreWajsbergAlgebra X W,
      @WajsbergAlgebra.isSupComm_toInvolutiveBEAlgebra X W⟩
  invFun A := @BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm X A.1.toBoundedBEAlgebra A.2
  left_inv _ :=
    WajsbergAlgebra.ext_inst (fun _ _ ↦ rfl)
      (fun x ↦ @WajsbergAlgebra.toInvolutiveBEAlgebra_bCompl X _ x) rfl
  right_inv A :=
    Subtype.ext <|
      PreWajsbergAlgebra.ext rfl (@BoundedBEAlgebra.bCompl_one X A.1.toBoundedBEAlgebra)
        (fun _ _ ↦ rfl)

/-- Bundled definitional equivalence between Wajsberg algebra structures on `X` and
join-commutative implicative-orthomodular algebra structures on `X`. -/
def WajsbergAlgebra.equivSupCommIOMAlgebra (X : Type*) :
    WajsbergAlgebra X ≃
      { A : ImplicativeOrthomodularAlgebra X // @IsSupComm X A.toBEAlgebra } where
  toFun W :=
    ⟨@WajsbergAlgebra.toImplicativeOrthomodularAlgebra X W,
      @WajsbergAlgebra.isSupComm_toInvolutiveBEAlgebra X W⟩
  invFun A := @BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm X A.1.toBoundedBEAlgebra A.2
  left_inv _ :=
    WajsbergAlgebra.ext_inst (fun _ _ ↦ rfl)
      (fun x ↦ @WajsbergAlgebra.toInvolutiveBEAlgebra_bCompl X _ x) rfl
  right_inv A :=
    Subtype.ext <|
      ImplicativeOrthomodularAlgebra.ext rfl
        (@BoundedBEAlgebra.bCompl_one X A.1.toBoundedBEAlgebra) (fun _ _ ↦ rfl)

/-- Bundled definitional equivalence between Wajsberg algebra structures on `X` and
join-commutative meta-Wajsberg algebra structures on `X`. -/
def WajsbergAlgebra.equivSupCommMetaWajsbergAlgebra (X : Type*) :
    WajsbergAlgebra X ≃
      { A : MetaWajsbergAlgebra X // @IsSupComm X A.toBEAlgebra } where
  toFun W :=
    ⟨@WajsbergAlgebra.toMetaWajsbergAlgebra X W,
      @WajsbergAlgebra.isSupComm_toInvolutiveBEAlgebra X W⟩
  invFun A := @BoundedBEAlgebra.toWajsbergAlgebraOfIsSupComm X A.1.toBoundedBEAlgebra A.2
  left_inv _ :=
    WajsbergAlgebra.ext_inst (fun _ _ ↦ rfl)
      (fun x ↦ @WajsbergAlgebra.toInvolutiveBEAlgebra_bCompl X _ x) rfl
  right_inv A :=
    Subtype.ext <|
      MetaWajsbergAlgebra.ext rfl (@BoundedBEAlgebra.bCompl_one X A.1.toBoundedBEAlgebra)
        (fun _ _ ↦ rfl)

/-- `Lemma \ref{cgqw-10}`: in a Wajsberg algebra $(X, \to, *, 1)$, the quantum order $\le_Q$
coincides with the Wajsberg order $\le$ (`wLe`). -/
theorem WajsbergAlgebra.leQ_iff_wLe (X : Type*) [WajsbergAlgebra X] (x y : X) :
    @leQ X (WajsbergAlgebra.toInvolutiveBEAlgebra X) x y ↔ WajsbergAlgebra.wLe x y := by
  let : InvolutiveBEAlgebra X := WajsbergAlgebra.toInvolutiveBEAlgebra X
  have hsup : IsSupComm X := WajsbergAlgebra.isSupComm_toInvolutiveBEAlgebra X
  constructor
  · intro h
    exact (WajsbergAlgebra.toInvolutiveBEAlgebra_le X x y).mp (le_of_leQ h)
  · intro h
    have hle : x ≤ y := (WajsbergAlgebra.toInvolutiveBEAlgebra_le X x y).mpr h
    rw [leQ_iff, cap_comm_of_isSupComm hsup x y, cap_eq_bCompl_imp_imp,
      (le_iff_imp_eq_one x y).mp hle, one_imp, bCompl_bCompl]

/-- `Proposition \ref{cgqw-20}(1)`–`(10)`: fundamental identities in a Wajsberg algebra
$(X, \to, *, 1)$ viewed as an involutive BE algebra. -/
theorem WajsbergAlgebra.prop_cgqw_20 (X : Type*) [WajsbergAlgebra X] (x y z : X) :
    let : InvolutiveBEAlgebra X := WajsbergAlgebra.toInvolutiveBEAlgebra X
    (imp x (cap x y) = imp x y ∧ imp x (cap (cap x y) x) = imp x y) ∧
    cap x (imp (bCompl x) y) = x ∧
    imp (imp x y) (cap x y) = x ∧
    imp (cap z x) (cap y x) = imp (cap z x) y ∧
    cap (bCompl (imp x y)) x = bCompl (imp x y) ∧
    cap (cap x y) y = cap x y ∧
    (leQ (cap x y) y ∧ leQ y (cup x y)) ∧
    cap (cap x y) (cap y z) = cap (cap x y) z ∧
    cap (cap x y) z = cap y (cap x z) ∧
    imp x (cap y z) = cap (imp x y) (imp x z) := by
  let Q : QuantumWajsbergAlgebra X := WajsbergAlgebra.toQuantumWajsbergAlgebra X
  let I : ImplicativeOrthomodularAlgebra X :=
    QuantumWajsbergAlgebra.toImplicativeOrthomodularAlgebra Q
  let : InvolutiveBEAlgebra X := Q.toInvolutiveBEAlgebra
  have hsup : IsSupComm X := WajsbergAlgebra.isSupComm_toInvolutiveBEAlgebra X
  have hcomm : ∀ a b : X, cap a b = cap b a := cap_comm_of_isSupComm hsup
  have h8 : ∀ a b c : X, cap (cap a b) (cap b c) = cap (cap a b) c :=
    @ImplicativeOrthomodularAlgebra.cap_cap_cap_right X I
  have h9 : ∀ a b c : X, cap (cap a b) c = cap b (cap a c) := by
    intro a b c
    calc
      cap (cap a b) c
        = cap (cap b a) c := by rw [hcomm a b]
      _ = cap (cap b a) (cap a c) := (h8 b a c).symm
      _ = cap (cap a c) (cap b a) := hcomm _ _
      _ = cap (cap c a) (cap a b) := by rw [hcomm a c, hcomm b a]
      _ = cap (cap c a) b := h8 c a b
      _ = cap b (cap c a) := hcomm _ _
      _ = cap b (cap a c) := by rw [hcomm c a]
  refine ⟨⟨Q.imp_cap_left x y, ?_⟩,
    @ImplicativeOrthomodularAlgebra.satisfiesIOM X I x y, ?_,
    @ImplicativeOrthomodularAlgebra.cap_imp_cap_right X I x y z,
    @ImplicativeOrthomodularAlgebra.bCompl_imp_cap_left X I x y,
    @ImplicativeOrthomodularAlgebra.cap_cap_self_right X I x y,
    @ImplicativeOrthomodularAlgebra.cap_leQ_right_and_right_leQ_cup X I x y,
    h8 x y z, h9 x y z, ?_⟩
  · rw [hcomm x y, @ImplicativeOrthomodularAlgebra.cap_cap_self_right X I y x,
      @ImplicativeOrthomodularAlgebra.imp_cap_right X I x y]
  · rw [hcomm x y]
    exact @ImplicativeOrthomodularAlgebra.imp_imp_cap_comm X I x y
  · calc
      imp x (cap y z)
        = imp x (cap x (cap y z)) := (Q.imp_cap_left x (cap y z)).symm
      _ = imp x (cap (cap y x) z) := by rw [← h9 y x z]
      _ = imp x (cap (cap x y) (cap z x)) := by
          rw [← h8 y x z, hcomm y x, hcomm x z]
      _ = cap (imp x y) (imp x z) := Q.imp_cap_cap x y z

/-- `Theorem \ref{cgqw-40}`: a pre-Wajsberg algebra $(X, \to, *, 1)$ is join-commutative (hence
induces a Wajsberg algebra) if and only if $x \le y \implies x \le_Q y$ for all $x, y \in X$. -/
theorem preWajsberg_isSupComm_iff_le_imp_leQ (X : Type*) [A : PreWajsbergAlgebra X] :
    IsSupComm X ↔ ∀ x y : X, x ≤ y → leQ x y := by
  constructor
  · intro hsup x y hxy
    rw [leQ_iff, cap_comm_of_isSupComm hsup x y, cap_eq_bCompl_imp_imp,
      (le_iff_imp_eq_one x y).mp hxy, one_imp, bCompl_bCompl]
  · intro h
    have hqw3 : ∀ a b : X, imp (cap a b) (cap b a) = 1 :=
      (PreWajsbergAlgebra.toMetaWajsbergAlgebra A).cap_imp_cap_comm
    rw [isSupComm_iff]
    intro x y
    have h1 : leQ (cap (bCompl x) (bCompl y)) (cap (bCompl y) (bCompl x)) :=
      h _ _ ((le_iff_imp_eq_one _ _).mpr (hqw3 (bCompl x) (bCompl y)))
    have h2 : leQ (cap (bCompl y) (bCompl x)) (cap (bCompl x) (bCompl y)) :=
      h _ _ ((le_iff_imp_eq_one _ _).mpr (hqw3 (bCompl y) (bCompl x)))
    apply bCompl_injective
    rw [bCompl_cup, bCompl_cup]
    exact leQ_antisymm h1 h2

/-- `Corollary \ref{cgqw-40-10}`: a pre-Wajsberg algebra is join-commutative (hence induces a
Wajsberg algebra) if and only if the relation $\le$ is antisymmetric. -/
theorem preWajsberg_isSupComm_iff_le_antisymm (X : Type*) [A : PreWajsbergAlgebra X] :
    IsSupComm X ↔ ∀ ⦃x y : X⦄, x ≤ y → y ≤ x → x = y := by
  constructor
  · intro hsup x y hxy hyx
    have h1 := (preWajsberg_isSupComm_iff_le_imp_leQ X).mp hsup x y hxy
    have h2 := (preWajsberg_isSupComm_iff_le_imp_leQ X).mp hsup y x hyx
    exact leQ_antisymm h1 h2
  · intro hanti
    rw [preWajsberg_isSupComm_iff_le_imp_leQ]
    intro x y hxy
    have hqw3 : ∀ a b : X, imp (cap a b) (cap b a) = 1 :=
      (PreWajsbergAlgebra.toMetaWajsbergAlgebra A).cap_imp_cap_comm
    have hyx_cap : cap y x = x := by
      rw [cap_eq_bCompl_imp_imp, (le_iff_imp_eq_one x y).mp hxy, one_imp, bCompl_bCompl]
    have hle1 : cap x y ≤ x := cap_le_left x y
    have hle2 : x ≤ cap x y := by
      conv_lhs => rw [← hyx_cap]
      exact (le_iff_imp_eq_one (cap y x) (cap x y)).mpr (hqw3 y x)
    exact (leQ_iff x y).mpr (hanti hle2 hle1)

/-- `Corollary \ref{cgqw-40-20}`: a quantum-Wajsberg algebra is join-commutative (hence induces a
Wajsberg algebra) if and only if the relation $\le$ is antisymmetric. -/
theorem quantumWajsberg_isSupComm_iff_le_antisymm (X : Type*) [A : QuantumWajsbergAlgebra X] :
    IsSupComm X ↔ ∀ ⦃x y : X⦄, x ≤ y → y ≤ x → x = y := by
  let P : PreWajsbergAlgebra X := QuantumWajsbergAlgebra.toPreWajsbergAlgebra A
  exact @preWajsberg_isSupComm_iff_le_antisymm X P

/-- `Theorem \ref{cgqw-50}`: an implicative-orthomodular algebra $(X, \to, *, 1)$ is
join-commutative (hence induces a Wajsberg algebra) if and only if for all $x, y \in X$:
(1) $x \le_Q x \Cup y$, and
(2) $(x \Cup y) \to x = y \to x$. -/
theorem iom_isSupComm_iff (X : Type*) [A : ImplicativeOrthomodularAlgebra X] :
    IsSupComm X ↔
      (∀ x y : X, leQ x (cup x y)) ∧ (∀ x y : X, imp (cup x y) x = imp y x) := by
  constructor
  · intro hsup
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [(isSupComm_iff.mp hsup) x y]
      exact (A.cap_leQ_right_and_right_leQ_cup y x).2
    · rw [(isSupComm_iff.mp hsup) x y]
      exact A.cup_imp_right y x
  · rintro ⟨h1, h2⟩
    rw [isSupComm_iff]
    intro x y
    have heq1 : cup x y = cup (cup y x) y := by
      rw [cup_def x y, ← h2 y x, ← cup_def (cup y x) y]
    have heq2 : cup y x = cup (cup x y) x := by
      rw [cup_def y x, ← h2 x y, ← cup_def (cup x y) x]
    have hle1 : leQ (cup x y) (cup y x) := by
      have h := h1 (cup x y) x
      rwa [← heq2] at h
    have hle2 : leQ (cup y x) (cup x y) := by
      have h := h1 (cup y x) y
      rwa [← heq1] at h
    exact leQ_antisymm hle1 hle2

/-- `Proposition \ref{cgqw-60}`: a meta-Wajsberg algebra is join-commutative (hence induces a
Wajsberg algebra) if and only if the relation $\le$ is antisymmetric. -/
theorem metaWajsberg_isSupComm_iff_le_antisymm (X : Type*) [A : MetaWajsbergAlgebra X] :
    IsSupComm X ↔ ∀ ⦃x y : X⦄, x ≤ y → y ≤ x → x = y := by
  constructor
  · intro hsup x y hxy hyx
    have h1 : leQ x y := by
      rw [leQ_iff, cap_comm_of_isSupComm hsup x y, cap_eq_bCompl_imp_imp,
        (le_iff_imp_eq_one x y).mp hxy, one_imp, bCompl_bCompl]
    have h2 : leQ y x := by
      rw [leQ_iff, cap_comm_of_isSupComm hsup y x, cap_eq_bCompl_imp_imp,
        (le_iff_imp_eq_one y x).mp hyx, one_imp, bCompl_bCompl]
    exact leQ_antisymm h1 h2
  · intro hanti
    rw [isSupComm_iff]
    intro x y
    have h1 : cup x y ≤ cup y x := (le_iff_imp_eq_one _ _).mpr (A.cup_imp_cup_comm x y)
    have h2 : cup y x ≤ cup x y := (le_iff_imp_eq_one _ _).mpr (A.cup_imp_cup_comm y x)
    exact hanti h1 h2

end CommutativeSection

end Papers.arxiv_2401_04140
