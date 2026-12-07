module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12066.Blowup
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import TauCeti.LinearAlgebra.PiTensorProduct.Sigma

import Mathlib.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Perm.Basic

/-!
# Abstract $N$-Regular Web Trace on `PiTensorProduct` (Eqs. (5)–(9))

Formalizes Section II.A (lines 211–267, Eqs. (5)–(9)) of
Sri Tata, *Rank-$N$ Dimer Models on Surfaces* (`arXiv:2408.12066v1`):

1. **Vertex and global tensors (`ketBlack`, `braWhite`, `globalKet`, `globalBra`)**: antisymmetric
   tensors at black and white vertices assembled into the global edge tensor space
   `WebTensorSpace Γ N R`.
2. **Web trace (`webTrace`)**: contraction of `(Φ e)ᵀ.mulVecLin` along all edges (Eq. (8)) and its
   coordinate permutation expansion `webTrace_eq_sum`.
3. **Ciliation clicks, disjoint unions, and gauge transformations**: sign changes `(-1)^(N + 1)`
   under `clickBlack`/`clickWhite`, multiplicativity on `disjointUnionRibbonGraph` (Eq. (9)),
   determinantal scaling under `gaugeConnection`, and `SL_N` gauge invariance.

Multiweb blowup expansions, loop-$k$ monodromy traces, and the transpose counterexample to literal
Eq. (6) live in `MultiwebSplit.lean`, `LoopMonodromy.lean`, and `TransposeCounterexample.lean`.
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv Module TauCeti
open scoped BigOperators Matrix TensorProduct

universe u v

/-! ### 1. Abstract $N$-Regular Web Trace on `PiTensorProduct` (Eqs. (5)–(9)) -/

section RegularWebTrace

/-- Canonical rank-`N` edge module `R^N` (`Fin N → R`) with standard basis `Pi.single i 1`. -/
abbrev EdgeSpace (N : ℕ) (R : Type v) : Type v := Fin N → R

/-- Global edge tensor product `⨂[R] (_ : Γ.E), (Fin N → R)` of a bipartite ribbon graph `Γ`. -/
abbrev WebTensorSpace (Γ : BipartiteRibbonGraph.{u}) (N : ℕ) (R : Type v) [CommRing R] :
    Type (max u v) := ⨂[R] (_ : Γ.E), EdgeSpace N R

/-- Canonical equivalence `(Σ v : V, {e : E // endOf e = v}) ≃ E` for any endpoint map. -/
def sigmaFiberEquiv {E V : Type*} (endOf : E → V) : (Σ v : V, {e : E // endOf e = v}) ≃ E :=
  ⟨fun p ↦ p.2.1, fun e ↦ ⟨endOf e, ⟨e, rfl⟩⟩, fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl, fun _ ↦ rfl⟩

@[simp]
theorem sigmaFiberEquiv_apply {E V : Type*} (endOf : E → V) (p : Σ v : V, {e : E // endOf e = v}) :
    sigmaFiberEquiv endOf p = p.2.1 := by rfl

@[simp]
theorem sigmaFiberEquiv_symm_apply {E V : Type*} (endOf : E → V) (e : E) :
    (sigmaFiberEquiv endOf).symm e = ⟨endOf e, ⟨e, rfl⟩⟩ := by rfl

/-- Canonical linear equivalence flattening `⨂_b ⨂_{e ∈ E_b} R^N` into `⨂_{e ∈ E} R^N`. -/
noncomputable def blackVertexTensorEquiv (Γ : BipartiteRibbonGraph.{u}) (N : ℕ) (R : Type v)
    [CommRing R] :
    (⨂[R] (b : Γ.B), ⨂[R] (_ : IncidentBlack Γ b), EdgeSpace N R) ≃ₗ[R] WebTensorSpace Γ N R :=
  (PiTensorProduct.sigmaEquiv (R := R)
    (M := fun (_ : Γ.B) (_ : IncidentBlack Γ _) ↦ EdgeSpace N R)).trans
    (PiTensorProduct.reindex R _ (sigmaFiberEquiv Γ.blackEnd))

/-- Canonical linear equivalence flattening `⨂_w ⨂_{e ∈ E_w} (R^N)*` into `⨂_{e ∈ E} (R^N)*`. -/
noncomputable def whiteVertexTensorEquiv (Γ : BipartiteRibbonGraph.{u}) (N : ℕ) (R : Type v)
    [CommRing R] :
    (⨂[R] (w : Γ.W), ⨂[R] (_ : IncidentWhite Γ w), Module.Dual R (EdgeSpace N R)) ≃ₗ[R]
      ⨂[R] (_ : Γ.E), Module.Dual R (EdgeSpace N R) :=
  (PiTensorProduct.sigmaEquiv (R := R)
    (M := fun (_ : Γ.W) (_ : IncidentWhite Γ _) ↦ Module.Dual R (EdgeSpace N R))).trans
    (PiTensorProduct.reindex R _ (sigmaFiberEquiv Γ.whiteEnd))

variable {Γ : BipartiteRibbonGraph.{u}} {N : ℕ} {R : Type v} [CommRing R]

/-- Black vertex antisymmetric ket tensor `|b⟩` (Eq. (5), `main.tex:215`). -/
noncomputable def ketBlack (hB : ∀ b : Γ.B, Γ.blackDegree b = N) (cil : Ciliation Γ) (b : Γ.B) :
    ⨂[R] (_ : IncidentBlack Γ b), EdgeSpace N R :=
  ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) •
    PiTensorProduct.tprod R (s := fun _ : IncidentBlack Γ b ↦ EdgeSpace N R) fun x ↦
      Pi.single (σ (((cil.blackOrder b).symm x).cast (hB b))) (1 : R)

theorem ketBlack_def (hB : ∀ b : Γ.B, Γ.blackDegree b = N) (cil : Ciliation Γ) (b : Γ.B) :
    ketBlack (R := R) hB cil b = ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) •
      PiTensorProduct.tprod R (s := fun _ : IncidentBlack Γ b ↦ EdgeSpace N R) fun x ↦
        Pi.single (σ (((cil.blackOrder b).symm x).cast (hB b))) (1 : R) := by rfl

/-- White vertex antisymmetric bra tensor `⟨w|` (Eq. (5), `main.tex:217`). -/
noncomputable def braWhite (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ) (w : Γ.W) :
    ⨂[R] (_ : IncidentWhite Γ w), Module.Dual R (EdgeSpace N R) :=
  ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) •
    PiTensorProduct.tprod R (s := fun _ : IncidentWhite Γ w ↦ Module.Dual R (EdgeSpace N R))
      fun x ↦ LinearMap.proj (R := R) (φ := fun _ : Fin N ↦ R)
        (σ (((cil.whiteOrder w).symm x).cast (hW w)))

theorem braWhite_def (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ) (w : Γ.W) :
    braWhite (R := R) hW cil w = ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) •
      PiTensorProduct.tprod R (s := fun _ : IncidentWhite Γ w ↦ Module.Dual R (EdgeSpace N R))
        fun x ↦ LinearMap.proj (R := R) (φ := fun _ : Fin N ↦ R)
          (σ (((cil.whiteOrder w).symm x).cast (hW w))) := by rfl

/-- Global black ket tensor `⨂_b |b⟩ ∈ ⨂_e V_e` (Eq. (7)). -/
noncomputable def globalKet (hB : ∀ b : Γ.B, Γ.blackDegree b = N) (cil : Ciliation Γ) :
    WebTensorSpace Γ N R :=
  blackVertexTensorEquiv Γ N R (PiTensorProduct.tprod R fun b : Γ.B ↦ ketBlack hB cil b)

theorem globalKet_def (hB : ∀ b : Γ.B, Γ.blackDegree b = N) (cil : Ciliation Γ) :
    globalKet (R := R) hB cil =
      blackVertexTensorEquiv Γ N R (PiTensorProduct.tprod R fun b : Γ.B ↦ ketBlack hB cil b) := by
  rfl

/-- Global white dual tensor `⨂_w ⟨w| ∈ ⨂_e V_e*` (Eq. (7)). -/
noncomputable def globalBraTensor (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ) :
    ⨂[R] (_ : Γ.E), Module.Dual R (EdgeSpace N R) :=
  whiteVertexTensorEquiv Γ N R (PiTensorProduct.tprod R fun w : Γ.W ↦ braWhite hW cil w)

/-- Global white contraction functional `⨂_w ⟨w| : (⨂_e V_e) →ₗ[R] R` (Eqs. (7)–(8)). -/
noncomputable def globalBra (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ) :
    Module.Dual R (WebTensorSpace Γ N R) :=
  PiTensorProduct.dualDistrib (globalBraTensor hW cil)

theorem globalBra_def (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ) :
    globalBra (R := R) hW cil = PiTensorProduct.dualDistrib (globalBraTensor hW cil) := by rfl

/-- Global edge connection operator `⨂_e ϕ_e` on `WebTensorSpace Γ N R` (Eq. (7)), using
`(Φ e)ᵀ.mulVecLin` (`|i, e⟩ ↦ ∑_j (Φ e)_{i,j} |j, e⟩`) so that `⟨j, e| ϕ_e |i, e⟩ = (Φ e)_{i,j}`
(repairing the missing transpose in Eq. (6), `main.tex:222`; see `TransposeCounterexample.lean`).
-/
noncomputable def edgeTensorAction (Φ : GraphConnection Γ N R) :
    WebTensorSpace Γ N R →ₗ[R] WebTensorSpace Γ N R :=
  PiTensorProduct.map fun e : Γ.E ↦ (Φ e)ᵀ.mulVecLin

theorem edgeTensorAction_def (Φ : GraphConnection Γ N R) :
    edgeTensorAction Φ = PiTensorProduct.map fun e : Γ.E ↦ (Φ e)ᵀ.mulVecLin := by rfl

/-- **Web trace** `tr(web, Φ) = (⨂_w ⟨w|) (⨂_e ϕ_e) (⨂_b |b⟩)` of an `N`-regular web (Eq. (8)). -/
noncomputable def webTrace (hB : ∀ b : Γ.B, Γ.blackDegree b = N)
    (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ) (Φ : GraphConnection Γ N R) : R :=
  globalBra hW cil (edgeTensorAction Φ (globalKet hB cil))

theorem webTrace_def (hB : ∀ b : Γ.B, Γ.blackDegree b = N)
    (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ) (Φ : GraphConnection Γ N R) :
    webTrace hB hW cil Φ = globalBra hW cil (edgeTensorAction Φ (globalKet hB cil)) := by rfl

/-- Explicit expansion of `globalKet` over `σB : Γ.B → Perm (Fin N)`. -/
theorem globalKet_eq_sum (hB : ∀ b : Γ.B, Γ.blackDegree b = N) (cil : Ciliation Γ) :
    globalKet (R := R) hB cil =
      ∑ σB : Γ.B → Equiv.Perm (Fin N), (∏ b : Γ.B, ((Equiv.Perm.sign (σB b) : ℤ) : R)) •
        PiTensorProduct.tprod R (s := fun _ : Γ.E ↦ EdgeSpace N R) fun e ↦
          Pi.single (σB (Γ.blackEnd e)
            (((cil.blackOrder (Γ.blackEnd e)).symm ⟨e, rfl⟩).cast (hB (Γ.blackEnd e)))) 1 := by
  simp only [globalKet, ketBlack, ← Int.cast_smul_eq_zsmul R]
  simp_rw [MultilinearMap.map_sum, map_sum, MultilinearMap.map_smul_univ, map_smul]
  simp [blackVertexTensorEquiv, sigmaFiberEquiv]

/-- Explicit expansion of `globalBra` over `σW : Γ.W → Perm (Fin N)`. -/
theorem globalBra_eq_sum (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ) :
    globalBra (R := R) hW cil =
      ∑ σW : Γ.W → Equiv.Perm (Fin N), (∏ w : Γ.W, ((Equiv.Perm.sign (σW w) : ℤ) : R)) •
        PiTensorProduct.dualDistrib
          (PiTensorProduct.tprod R (s := fun _ : Γ.E ↦ Module.Dual R (EdgeSpace N R)) fun e ↦
            LinearMap.proj (R := R) (φ := fun _ : Fin N ↦ R) (σW (Γ.whiteEnd e)
              (((cil.whiteOrder (Γ.whiteEnd e)).symm ⟨e, rfl⟩).cast (hW (Γ.whiteEnd e))))) := by
  simp only [globalBra, globalBraTensor, braWhite, ← Int.cast_smul_eq_zsmul R]
  simp_rw [MultilinearMap.map_sum, map_sum, MultilinearMap.map_smul_univ, map_smul]
  simp [whiteVertexTensorEquiv, sigmaFiberEquiv]

/-- **Coordinate expansion of `webTrace`** over `σB : Γ.B → Perm (Fin N)` and
`σW : Γ.W → Perm (Fin N)`. -/
theorem webTrace_eq_sum (hB : ∀ b : Γ.B, Γ.blackDegree b = N)
    (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ) (Φ : GraphConnection Γ N R) :
    webTrace hB hW cil Φ =
      ∑ σB : Γ.B → Equiv.Perm (Fin N), ∑ σW : Γ.W → Equiv.Perm (Fin N),
        (∏ b : Γ.B, ((Equiv.Perm.sign (σB b) : ℤ) : R)) *
          (∏ w : Γ.W, ((Equiv.Perm.sign (σW w) : ℤ) : R)) *
          ∏ e : Γ.E, Φ e
            (σB (Γ.blackEnd e) ((cil.blackPos e).cast (hB (Γ.blackEnd e))))
            (σW (Γ.whiteEnd e) ((cil.whitePos e).cast (hW (Γ.whiteEnd e)))) := by
  rw [webTrace, globalBra_eq_sum hW cil, globalKet_eq_sum hB cil, map_sum, LinearMap.sum_apply]
  simp_rw [map_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σB _ ↦ Finset.sum_congr rfl fun σW _ ↦ ?_
  simp only [edgeTensorAction, map_smul, PiTensorProduct.map_tprod, LinearMap.smul_apply,
    PiTensorProduct.dualDistrib_apply, smul_eq_mul, LinearMap.proj_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply, Ciliation.blackPos_def,
    Ciliation.whitePos_def]; ring

private lemma antisym_click {ι M : Type*} [AddCommGroup M] [Module R M] {d : ℕ} (hd : d = N)
    (hpos : 0 < d) (ord ord' : Fin d ≃ ι) (hord : ∀ k, ord' k = ord (finRotate d k))
    (v : Fin N → M) :
    (∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) •
      PiTensorProduct.tprod R (s := fun _ : ι ↦ M) fun x ↦ v (σ ((ord'.symm x).cast hd))) =
      (-1 : R) ^ (N + 1) • ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) •
        PiTensorProduct.tprod R (s := fun _ : ι ↦ M) fun x ↦ v (σ ((ord.symm x).cast hd)) := by
  subst hd
  have hsymm : ∀ x, ord'.symm x = (finRotate d).symm (ord.symm x) := fun x ↦ by
    apply ord'.injective
    rw [ord'.apply_symm_apply, hord, Equiv.apply_symm_apply, ord.apply_symm_apply]
  simp_rw [Fin.cast_eq_self, hsymm]
  rw [Finset.smul_sum, ← Fintype.sum_equiv (Equiv.mulRight (finRotate d)) _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hnp : (-1 : ℤ) ^ (d - 1) = (-1 : ℤ) ^ (d + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'; simp [pow_succ]
  have hsign : ((Equiv.Perm.sign (σ * finRotate d) : ℤ) : R) =
      (-1 : R) ^ (d + 1) * ((Equiv.Perm.sign σ : ℤ) : R) := by
    rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, sign_finRotate,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, hnp]; push_cast; ring
  change (Equiv.Perm.sign (σ * finRotate d) : ℤ) • PiTensorProduct.tprod R (s := fun _ : ι ↦ M)
    (fun x ↦ v ((σ * finRotate d) ((finRotate d).symm (ord.symm x)))) = _
  rw [← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R, hsign, mul_smul]
  congr 2; exact congrArg (PiTensorProduct.tprod R)
    (funext fun x ↦ by rw [Equiv.Perm.mul_apply, Equiv.apply_symm_apply])

private lemma pow_finRotate_val {α : Type*} (f : Equiv.Perm α) {d : ℕ} (hd : 0 < d) {x₀ : α}
    (hpow : (f ^ d) x₀ = x₀) (k : Fin d) : (f ^ (finRotate d k).val) x₀ = (f ^ k.val) (f x₀) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp k.2) with hlt | heq
  · rw [congrArg Fin.val (finRotate_of_lt hlt : finRotate (m + 1) ⟨k.val, k.2⟩ = _),
      pow_succ, Equiv.Perm.mul_apply]
  · rw [show k = Fin.last m from Fin.ext heq, finRotate_last, Fin.val_zero, pow_zero,
      Equiv.Perm.one_apply, Fin.val_last, ← Equiv.Perm.mul_apply, ← pow_succ, hpow]

/-- Clicking a ciliation at `b₀` multiplies `ketBlack` at `b₀` by `(-1)^(N + 1)`. -/
theorem ketBlack_clickBlack_self (hB : ∀ b : Γ.B, Γ.blackDegree b = N) (cil : Ciliation Γ)
    (b₀ : Γ.B) :
    ketBlack (R := R) hB (cil.clickBlack b₀) b₀ =
      (-1 : R) ^ (N + 1) • ketBlack (R := R) hB cil b₀ := by
  rw [ketBlack_def, ketBlack_def]
  exact antisym_click (hB b₀) (Γ.blackDegree_pos b₀) (cil.blackOrder b₀)
    ((cil.clickBlack b₀).blackOrder b₀) (fun k ↦ Subtype.ext <| by
      rw [Ciliation.blackOrder_apply, Ciliation.blackOrder_apply,
        Ciliation.clickBlack_firstBlack_self, coe_rotBInvFiber_apply]
      exact (pow_finRotate_val Γ.rotB⁻¹ (Γ.blackDegree_pos b₀)
        (rotBInv_pow_blackDegree Γ b₀ (cil.firstBlack b₀)) k).symm)
    (fun i ↦ Pi.single (M := fun _ : Fin N ↦ R) i 1)

/-- Clicking a ciliation at `w₀` multiplies `braWhite` at `w₀` by `(-1)^(N + 1)`. -/
theorem braWhite_clickWhite_self (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ)
    (w₀ : Γ.W) :
    braWhite (R := R) hW (cil.clickWhite w₀) w₀ =
      (-1 : R) ^ (N + 1) • braWhite (R := R) hW cil w₀ := by
  rw [braWhite_def, braWhite_def]
  exact antisym_click (hW w₀) (Γ.whiteDegree_pos w₀) (cil.whiteOrder w₀)
    ((cil.clickWhite w₀).whiteOrder w₀) (fun k ↦ Subtype.ext <| by
      rw [Ciliation.whiteOrder_apply, Ciliation.whiteOrder_apply,
        Ciliation.clickWhite_firstWhite_self, coe_rotWFiber_apply]
      exact (pow_finRotate_val Γ.rotW (Γ.whiteDegree_pos w₀)
        (rotW_pow_whiteDegree Γ w₀ (cil.firstWhite w₀)) k).symm)
    (fun i ↦ LinearMap.proj (R := R) (φ := fun _ : Fin N ↦ R) i)

/-- **Black ciliation click sign** (`main.tex:240`). -/
theorem webTrace_clickBlack (hB : ∀ b : Γ.B, Γ.blackDegree b = N)
    (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ) (b₀ : Γ.B)
    (Φ : GraphConnection Γ N R) :
    webTrace hB hW (cil.clickBlack b₀) Φ = (-1 : R) ^ (N + 1) * webTrace hB hW cil Φ := by
  have hk : (fun b ↦ ketBlack (R := R) hB (cil.clickBlack b₀) b) =
      fun b ↦ (if b = b₀ then (-1 : R) ^ (N + 1) else 1) • ketBlack (R := R) hB cil b :=
    funext fun b ↦ by
      by_cases hb : b = b₀
      · subst hb; simp [ketBlack_clickBlack_self]
      · simp only [hb, ↓reduceIte, one_smul, ketBlack_def]
        simp_rw [show (cil.clickBlack b₀).blackOrder b = cil.blackOrder b from Equiv.ext fun _ ↦
          Subtype.ext (by simp [Ciliation.blackOrder_apply, cil.clickBlack_firstBlack_of_ne hb])]
  have hb : globalBra (R := R) hW (cil.clickBlack b₀) = globalBra (R := R) hW cil :=
    congrArg (fun f ↦ PiTensorProduct.dualDistrib (whiteVertexTensorEquiv Γ N R
      (PiTensorProduct.tprod R f))) <| funext fun w ↦ by
      rw [braWhite_def, braWhite_def]
      simp_rw [show (cil.clickBlack b₀).whiteOrder w = cil.whiteOrder w from Equiv.ext fun _ ↦
        Subtype.ext (by simp [Ciliation.whiteOrder_apply])]
  rw [webTrace_def, hb, globalKet_def, hk, MultilinearMap.map_smul_univ]
  simp_rw [RingHom.id_apply]
  rw [Finset.prod_ite_eq' Finset.univ b₀,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ _) h),
    map_smul, map_smul, map_smul, smul_eq_mul]; rfl

/-- **White ciliation click sign** (`main.tex:240`). -/
theorem webTrace_clickWhite (hB : ∀ b : Γ.B, Γ.blackDegree b = N)
    (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ) (w₀ : Γ.W)
    (Φ : GraphConnection Γ N R) :
    webTrace hB hW (cil.clickWhite w₀) Φ = (-1 : R) ^ (N + 1) * webTrace hB hW cil Φ := by
  have hb : (fun w ↦ braWhite (R := R) hW (cil.clickWhite w₀) w) =
      fun w ↦ (if w = w₀ then (-1 : R) ^ (N + 1) else 1) • braWhite (R := R) hW cil w :=
    funext fun w ↦ by
      by_cases hw : w = w₀
      · subst hw; simp [braWhite_clickWhite_self]
      · simp only [hw, ↓reduceIte, one_smul, braWhite_def]
        simp_rw [show (cil.clickWhite w₀).whiteOrder w = cil.whiteOrder w from Equiv.ext fun _ ↦
          Subtype.ext (by simp [Ciliation.whiteOrder_apply, cil.clickWhite_firstWhite_of_ne hw])]
  have hk : globalKet (R := R) hB (cil.clickWhite w₀) = globalKet (R := R) hB cil :=
    congrArg (fun f ↦ blackVertexTensorEquiv Γ N R (PiTensorProduct.tprod R f)) <| funext fun b ↦ by
      rw [ketBlack_def, ketBlack_def]
      simp_rw [show (cil.clickWhite w₀).blackOrder b = cil.blackOrder b from Equiv.ext fun _ ↦
        Subtype.ext (by simp [Ciliation.blackOrder_apply])]
  rw [webTrace_def, hk, globalBra_def, globalBraTensor, hb, MultilinearMap.map_smul_univ]
  simp_rw [RingHom.id_apply]
  rw [Finset.prod_ite_eq' Finset.univ w₀,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ _) h),
    map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]; rfl

/-- For odd `N`, `webTrace` is invariant under black ciliation clicks (`main.tex:240`). -/
theorem webTrace_clickBlack_odd (hodd : Odd N) (hB : ∀ b : Γ.B, Γ.blackDegree b = N)
    (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ) (b₀ : Γ.B)
    (Φ : GraphConnection Γ N R) :
    webTrace hB hW (cil.clickBlack b₀) Φ = webTrace hB hW cil Φ := by
  rw [webTrace_clickBlack hB hW cil b₀ Φ, (hodd.add_odd odd_one).neg_one_pow, one_mul]

/-- For odd `N`, `webTrace` is invariant under white ciliation clicks (`main.tex:240`). -/
theorem webTrace_clickWhite_odd (hodd : Odd N) (hB : ∀ b : Γ.B, Γ.blackDegree b = N)
    (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ) (w₀ : Γ.W)
    (Φ : GraphConnection Γ N R) :
    webTrace hB hW (cil.clickWhite w₀) Φ = webTrace hB hW cil Φ := by
  rw [webTrace_clickWhite hB hW cil w₀ Φ, (hodd.add_odd odd_one).neg_one_pow, one_mul]

private lemma isCycleOn_of_semiconj_inj {α β : Type*} {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    {s : Set α} {t : Set β} (g : α → β) (hg : ∀ x, g (σ x) = τ (g x))
    (ht : t = g '' s) (hcyc : σ.IsCycleOn s) : τ.IsCycleOn t := by
  subst ht
  refine ⟨⟨fun _ ⟨x, hx, h⟩ ↦ h ▸ ⟨σ x, hcyc.1.mapsTo hx, hg x⟩, τ.injective.injOn,
      fun _ ⟨x, hx, h⟩ ↦ ?_⟩,
    fun _ ⟨x, hx, h1⟩ _ ⟨y, hy, h2⟩ ↦ h1 ▸ h2 ▸ (hcyc.2 hx hy).map hg⟩
  obtain ⟨y, hy, rfl⟩ := hcyc.1.surjOn hx
  exact ⟨g y, ⟨y, hy, rfl⟩, h ▸ (hg y).symm⟩

/-- Disjoint-sum bijection preserves single-cycle vertex fiber orbits. -/
lemma isCycleOn_sumCongr_fiber {E₁ E₂ V₁ V₂ : Type*} (end₁ : E₁ → V₁) (end₂ : E₂ → V₂)
    (rot₁ : Equiv.Perm E₁) (rot₂ : Equiv.Perm E₂)
    (hcyc₁ : ∀ v₁, rot₁.IsCycleOn (end₁ ⁻¹' {v₁}))
    (hcyc₂ : ∀ v₂, rot₂.IsCycleOn (end₂ ⁻¹' {v₂})) (v : V₁ ⊕ V₂) :
    Equiv.Perm.IsCycleOn (Equiv.sumCongr rot₁ rot₂) (Sum.map end₁ end₂ ⁻¹' {v}) := by
  rcases v with v₁ | v₂
  · exact isCycleOn_of_semiconj_inj Sum.inl (fun _ ↦ rfl)
      (Set.ext fun x ↦ by rcases x with _ | _ <;> simp) (hcyc₁ v₁)
  · exact isCycleOn_of_semiconj_inj Sum.inr (fun _ ↦ rfl)
      (Set.ext fun x ↦ by rcases x with _ | _ <;> simp) (hcyc₂ v₂)

/-- Disjoint union `Γ₁ ⊔ Γ₂` of two finite bipartite ribbon graphs. -/
@[expose]
def disjointUnionRibbonGraph (Γ₁ Γ₂ : BipartiteRibbonGraph.{u}) : BipartiteRibbonGraph.{u} where
  E := Γ₁.E ⊕ Γ₂.E; B := Γ₁.B ⊕ Γ₂.B; W := Γ₁.W ⊕ Γ₂.W
  fintypeE := inferInstance; fintypeB := inferInstance; fintypeW := inferInstance
  decidableEqE := inferInstance; decidableEqB := inferInstance; decidableEqW := inferInstance
  blackEnd := Sum.map Γ₁.blackEnd Γ₂.blackEnd
  whiteEnd := Sum.map Γ₁.whiteEnd Γ₂.whiteEnd
  rotB := Equiv.sumCongr Γ₁.rotB Γ₂.rotB; rotW := Equiv.sumCongr Γ₁.rotW Γ₂.rotW
  blackEnd_surjective := Γ₁.blackEnd_surjective.sumMap Γ₂.blackEnd_surjective
  whiteEnd_surjective := Γ₁.whiteEnd_surjective.sumMap Γ₂.whiteEnd_surjective
  isCycleOn_rotB := isCycleOn_sumCongr_fiber _ _ _ _ Γ₁.isCycleOn_rotB Γ₂.isCycleOn_rotB
  isCycleOn_rotW := isCycleOn_sumCongr_fiber _ _ _ _ Γ₁.isCycleOn_rotW Γ₂.isCycleOn_rotW

private lemma card_sum_map_fiber {E₁ E₂ V₁ V₂ : Type*} [Fintype E₁] [Fintype E₂]
    [DecidableEq V₁] [DecidableEq V₂] (f₁ : E₁ → V₁) (f₂ : E₂ → V₂)
    [∀ v, Fintype {e : E₁ ⊕ E₂ // Sum.map f₁ f₂ e = v}] (v : V₁ ⊕ V₂) :
    Fintype.card {e : E₁ ⊕ E₂ // Sum.map f₁ f₂ e = v} =
      Sum.elim (fun v₁ ↦ Fintype.card {e₁ : E₁ // f₁ e₁ = v₁})
        (fun v₂ ↦ Fintype.card {e₂ : E₂ // f₂ e₂ = v₂}) v := by
  rcases v with v₁ | v₂
  · exact Fintype.card_congr
      ⟨fun ⟨x, hx⟩ ↦ match x, hx with | Sum.inl e₁, hx => ⟨e₁, Sum.inl.inj hx⟩,
       fun y ↦ ⟨Sum.inl y.1, congrArg Sum.inl y.2⟩,
       fun ⟨x, hx⟩ ↦ by rcases x with _ | _ <;> [rfl; cases hx], fun _ ↦ rfl⟩
  · exact Fintype.card_congr
      ⟨fun ⟨x, hx⟩ ↦ match x, hx with | Sum.inr e₂, hx => ⟨e₂, Sum.inr.inj hx⟩,
       fun y ↦ ⟨Sum.inr y.1, congrArg Sum.inr y.2⟩,
       fun ⟨x, hx⟩ ↦ by rcases x with _ | _ <;> [cases hx; rfl], fun _ ↦ rfl⟩

/-- Black vertex degrees on `disjointUnionRibbonGraph Γ₁ Γ₂` preserve regularity. -/
theorem disjointUnionRibbonGraph_blackDegree {Γ₁ Γ₂ : BipartiteRibbonGraph.{u}}
    (hB₁ : ∀ b : Γ₁.B, Γ₁.blackDegree b = N) (hB₂ : ∀ b : Γ₂.B, Γ₂.blackDegree b = N)
    (b : (disjointUnionRibbonGraph Γ₁ Γ₂).B) :
    (disjointUnionRibbonGraph Γ₁ Γ₂).blackDegree b = N := by
  rw [BipartiteRibbonGraph.blackDegree_def]
  exact (card_sum_map_fiber Γ₁.blackEnd Γ₂.blackEnd b).trans
    (by rcases b with b₁ | b₂ <;> simp [← BipartiteRibbonGraph.blackDegree_def, hB₁, hB₂])

/-- White vertex degrees on `disjointUnionRibbonGraph Γ₁ Γ₂` preserve regularity. -/
theorem disjointUnionRibbonGraph_whiteDegree {Γ₁ Γ₂ : BipartiteRibbonGraph.{u}}
    (hW₁ : ∀ w : Γ₁.W, Γ₁.whiteDegree w = N) (hW₂ : ∀ w : Γ₂.W, Γ₂.whiteDegree w = N)
    (w : (disjointUnionRibbonGraph Γ₁ Γ₂).W) :
    (disjointUnionRibbonGraph Γ₁ Γ₂).whiteDegree w = N := by
  rw [BipartiteRibbonGraph.whiteDegree_def]
  exact (card_sum_map_fiber Γ₁.whiteEnd Γ₂.whiteEnd w).trans
    (by rcases w with w₁ | w₂ <;> simp [← BipartiteRibbonGraph.whiteDegree_def, hW₁, hW₂])

/-- Induced ciliation on `disjointUnionRibbonGraph Γ₁ Γ₂`. -/
def disjointUnionCiliation {Γ₁ Γ₂ : BipartiteRibbonGraph.{u}} (cil₁ : Ciliation Γ₁)
    (cil₂ : Ciliation Γ₂) : Ciliation (disjointUnionRibbonGraph Γ₁ Γ₂) where
  firstBlack := Sum.rec
    (fun b₁ ↦ ⟨Sum.inl (cil₁.firstBlack b₁).1, congrArg Sum.inl (cil₁.firstBlack b₁).2⟩)
    (fun b₂ ↦ ⟨Sum.inr (cil₂.firstBlack b₂).1, congrArg Sum.inr (cil₂.firstBlack b₂).2⟩)
  firstWhite := Sum.rec
    (fun w₁ ↦ ⟨Sum.inl (cil₁.firstWhite w₁).1, congrArg Sum.inl (cil₁.firstWhite w₁).2⟩)
    (fun w₂ ↦ ⟨Sum.inr (cil₂.firstWhite w₂).1, congrArg Sum.inr (cil₂.firstWhite w₂).2⟩)

/-- Induced graph connection on `disjointUnionRibbonGraph Γ₁ Γ₂`. -/
def disjointUnionConnection {Γ₁ Γ₂ : BipartiteRibbonGraph.{u}} (Φ₁ : GraphConnection Γ₁ N R)
    (Φ₂ : GraphConnection Γ₂ N R) : GraphConnection (disjointUnionRibbonGraph Γ₁ Γ₂) N R :=
  Sum.elim Φ₁ Φ₂

private lemma semiconj_pow_apply {α β : Type*} (g : α → β) (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (h : ∀ x, τ (g x) = g (σ x)) (m : ℕ) (x : α) : (τ ^ m) (g x) = g ((σ ^ m) x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h]

private lemma order_symm_cast_of_apply {E E' : Type*} {d d' : ℕ} (hd : d = N) (hd' : d' = N)
    (ord : Fin d ≃ E) (ord' : Fin d' ≃ E') (inj : E → E')
    (hord : ∀ k : Fin d, ord' (k.cast (hd.trans hd'.symm)) = inj (ord k)) (x : E) :
    (ord'.symm (inj x)).cast hd' = (ord.symm x).cast hd := by
  have hk := hord (ord.symm x); rw [ord.apply_symm_apply] at hk
  rw [← hk, ord'.symm_apply_apply, Fin.cast_cast]

private lemma pos_cast_of_semiconj {E E' : Type*} {P : E → Prop} {P' : E' → Prop} {d d' : ℕ}
    (hd : d = N) (hd' : d' = N) (g : E → E') (hg : ∀ {e}, P e → P' (g e))
    (rot : Equiv.Perm E) (rot' : Equiv.Perm E') (hrot : ∀ e, rot' (g e) = g (rot e))
    (ord : Fin d ≃ Subtype P) (ord' : Fin d' ≃ Subtype P') (x₀ : Subtype P)
    (ho : ∀ k, (ord k).1 = (rot ^ k.val) x₀.1) (ho' : ∀ k, (ord' k).1 = (rot' ^ k.val) (g x₀.1))
    (x : Subtype P) :
    (ord'.symm ⟨g x.1, hg x.2⟩).cast hd' = (ord.symm x).cast hd :=
  order_symm_cast_of_apply hd hd' ord ord' (fun y ↦ ⟨g y.1, hg y.2⟩)
    (fun k ↦ Subtype.ext <| (ho' _).trans <|
      (semiconj_pow_apply g rot rot' hrot k.val x₀.1).trans (congrArg g (ho k).symm)) x

/-- **Multiplicativity of `webTrace` under disjoint union** of `N`-regular webs. -/
theorem webTrace_disjointUnion {Γ₁ Γ₂ : BipartiteRibbonGraph.{u}}
    (hB₁ : ∀ b : Γ₁.B, Γ₁.blackDegree b = N) (hW₁ : ∀ w : Γ₁.W, Γ₁.whiteDegree w = N)
    (hB₂ : ∀ b : Γ₂.B, Γ₂.blackDegree b = N) (hW₂ : ∀ w : Γ₂.W, Γ₂.whiteDegree w = N)
    (cil₁ : Ciliation Γ₁) (cil₂ : Ciliation Γ₂)
    (Φ₁ : GraphConnection Γ₁ N R) (Φ₂ : GraphConnection Γ₂ N R) :
    webTrace (disjointUnionRibbonGraph_blackDegree hB₁ hB₂)
        (disjointUnionRibbonGraph_whiteDegree hW₁ hW₂)
        (disjointUnionCiliation cil₁ cil₂) (disjointUnionConnection Φ₁ Φ₂) =
      webTrace hB₁ hW₁ cil₁ Φ₁ * webTrace hB₂ hW₂ cil₂ Φ₂ := by
  have hB₁₂ := disjointUnionRibbonGraph_blackDegree hB₁ hB₂
  have hW₁₂ := disjointUnionRibbonGraph_whiteDegree hW₁ hW₂
  let cilU := disjointUnionCiliation cil₁ cil₂
  have hb₁ : ∀ e₁ : Γ₁.E, (cilU.blackPos (Sum.inl e₁)).cast (hB₁₂ (Sum.inl (Γ₁.blackEnd e₁))) =
      (cil₁.blackPos e₁).cast (hB₁ _) := fun e₁ ↦ by
    rw [Ciliation.blackPos_def cilU (e := (Sum.inl e₁ : Γ₁.E ⊕ Γ₂.E)), Ciliation.blackPos_def]
    exact pos_cast_of_semiconj (hB₁ _) (hB₁₂ _) Sum.inl (congrArg Sum.inl) Γ₁.rotB⁻¹
      (Equiv.sumCongr Γ₁.rotB Γ₂.rotB)⁻¹ (fun _ ↦ rfl) _
      (cilU.blackOrder (Sum.inl (Γ₁.blackEnd e₁))) (cil₁.firstBlack _)
      (cil₁.blackOrder_apply _) (cilU.blackOrder_apply (Sum.inl (Γ₁.blackEnd e₁))) ⟨e₁, rfl⟩
  have hb₂ : ∀ e₂ : Γ₂.E, (cilU.blackPos (Sum.inr e₂)).cast (hB₁₂ (Sum.inr (Γ₂.blackEnd e₂))) =
      (cil₂.blackPos e₂).cast (hB₂ _) := fun e₂ ↦ by
    rw [Ciliation.blackPos_def cilU (e := (Sum.inr e₂ : Γ₁.E ⊕ Γ₂.E)), Ciliation.blackPos_def]
    exact pos_cast_of_semiconj (hB₂ _) (hB₁₂ _) Sum.inr (congrArg Sum.inr) Γ₂.rotB⁻¹
      (Equiv.sumCongr Γ₁.rotB Γ₂.rotB)⁻¹ (fun _ ↦ rfl) _
      (cilU.blackOrder (Sum.inr (Γ₂.blackEnd e₂))) (cil₂.firstBlack _)
      (cil₂.blackOrder_apply _) (cilU.blackOrder_apply (Sum.inr (Γ₂.blackEnd e₂))) ⟨e₂, rfl⟩
  have hw₁ : ∀ e₁ : Γ₁.E, (cilU.whitePos (Sum.inl e₁)).cast (hW₁₂ (Sum.inl (Γ₁.whiteEnd e₁))) =
      (cil₁.whitePos e₁).cast (hW₁ _) := fun e₁ ↦ by
    rw [Ciliation.whitePos_def cilU (e := (Sum.inl e₁ : Γ₁.E ⊕ Γ₂.E)), Ciliation.whitePos_def]
    exact pos_cast_of_semiconj (hW₁ _) (hW₁₂ _) Sum.inl (congrArg Sum.inl) Γ₁.rotW
      (Equiv.sumCongr Γ₁.rotW Γ₂.rotW) (fun _ ↦ rfl) _
      (cilU.whiteOrder (Sum.inl (Γ₁.whiteEnd e₁))) (cil₁.firstWhite _)
      (cil₁.whiteOrder_apply _) (cilU.whiteOrder_apply (Sum.inl (Γ₁.whiteEnd e₁))) ⟨e₁, rfl⟩
  have hw₂ : ∀ e₂ : Γ₂.E, (cilU.whitePos (Sum.inr e₂)).cast (hW₁₂ (Sum.inr (Γ₂.whiteEnd e₂))) =
      (cil₂.whitePos e₂).cast (hW₂ _) := fun e₂ ↦ by
    rw [Ciliation.whitePos_def cilU (e := (Sum.inr e₂ : Γ₁.E ⊕ Γ₂.E)), Ciliation.whitePos_def]
    exact pos_cast_of_semiconj (hW₂ _) (hW₁₂ _) Sum.inr (congrArg Sum.inr) Γ₂.rotW
      (Equiv.sumCongr Γ₁.rotW Γ₂.rotW) (fun _ ↦ rfl) _
      (cilU.whiteOrder (Sum.inr (Γ₂.whiteEnd e₂))) (cil₂.firstWhite _)
      (cil₂.whiteOrder_apply _) (cilU.whiteOrder_apply (Sum.inr (Γ₂.whiteEnd e₂))) ⟨e₂, rfl⟩
  rw [webTrace_eq_sum, webTrace_eq_sum, webTrace_eq_sum]
  change ∑ σB : Γ₁.B ⊕ Γ₂.B → Equiv.Perm (Fin N), ∑ σW : Γ₁.W ⊕ Γ₂.W → Equiv.Perm (Fin N), _ = _
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow Γ₁.B Γ₂.B (Equiv.Perm (Fin N))).symm]
  simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σB₁ _ ↦ Finset.sum_congr rfl fun σB₂ _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow Γ₁.W Γ₂.W (Equiv.Perm (Fin N))).symm]
  simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σW₁ _ ↦ Finset.sum_congr rfl fun σW₂ _ ↦ ?_
  have hpB : (∏ b : (disjointUnionRibbonGraph Γ₁ Γ₂).B,
      ((Equiv.Perm.sign ((Equiv.sumArrowEquivProdArrow Γ₁.B Γ₂.B _).symm (σB₁, σB₂) b) : ℤ) : R)) =
      (∏ b₁ : Γ₁.B, ((Equiv.Perm.sign (σB₁ b₁) : ℤ) : R)) *
        (∏ b₂ : Γ₂.B, ((Equiv.Perm.sign (σB₂ b₂) : ℤ) : R)) :=
    Fintype.prod_sum_type _
  have hpW : (∏ w : (disjointUnionRibbonGraph Γ₁ Γ₂).W,
      ((Equiv.Perm.sign ((Equiv.sumArrowEquivProdArrow Γ₁.W Γ₂.W _).symm (σW₁, σW₂) w) : ℤ) : R)) =
      (∏ w₁ : Γ₁.W, ((Equiv.Perm.sign (σW₁ w₁) : ℤ) : R)) *
        (∏ w₂ : Γ₂.W, ((Equiv.Perm.sign (σW₂ w₂) : ℤ) : R)) :=
    Fintype.prod_sum_type _
  have hpE : (∏ e : (disjointUnionRibbonGraph Γ₁ Γ₂).E,
      disjointUnionConnection Φ₁ Φ₂ e
        ((Equiv.sumArrowEquivProdArrow Γ₁.B Γ₂.B _).symm (σB₁, σB₂)
          ((disjointUnionRibbonGraph Γ₁ Γ₂).blackEnd e)
          ((cilU.blackPos e).cast (hB₁₂ ((disjointUnionRibbonGraph Γ₁ Γ₂).blackEnd e))))
        ((Equiv.sumArrowEquivProdArrow Γ₁.W Γ₂.W _).symm (σW₁, σW₂)
          ((disjointUnionRibbonGraph Γ₁ Γ₂).whiteEnd e)
          ((cilU.whitePos e).cast (hW₁₂ ((disjointUnionRibbonGraph Γ₁ Γ₂).whiteEnd e))))) =
      (∏ e₁ : Γ₁.E, Φ₁ e₁ (σB₁ (Γ₁.blackEnd e₁) ((cil₁.blackPos e₁).cast (hB₁ _)))
        (σW₁ (Γ₁.whiteEnd e₁) ((cil₁.whitePos e₁).cast (hW₁ _)))) *
      (∏ e₂ : Γ₂.E, Φ₂ e₂ (σB₂ (Γ₂.blackEnd e₂) ((cil₂.blackPos e₂).cast (hB₂ _)))
        (σW₂ (Γ₂.whiteEnd e₂) ((cil₂.whitePos e₂).cast (hW₂ _)))) :=
    (Fintype.prod_sum_type _).trans (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun e₁ _ ↦
        congrArg₂ (Φ₁ e₁) (congrArg (σB₁ _) (hb₁ e₁)) (congrArg (σW₁ _) (hw₁ e₁)))
      (Finset.prod_congr rfl fun e₂ _ ↦
        congrArg₂ (Φ₂ e₂) (congrArg (σB₂ _) (hb₂ e₂)) (congrArg (σW₂ _) (hw₂ e₂))))
  rw [hpB, hpW, hpE]; ring

private lemma map_antisym_tprod_eq_det_smul {ι M : Type*} [AddCommGroup M] [Module R M]
    (slot : ι ≃ Fin N) (v : Fin N → M) (f : M →ₗ[R] M) (g : Matrix (Fin N) (Fin N) R)
    (hfv : ∀ j : Fin N, f (v j) = ∑ i : Fin N, g i j • v i) :
    PiTensorProduct.map (fun _ : ι ↦ f)
        (∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) •
          PiTensorProduct.tprod R (s := fun _ : ι ↦ M) fun x ↦ v (σ (slot x))) =
      g.det • ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) •
        PiTensorProduct.tprod R (s := fun _ : ι ↦ M) fun x ↦ v (σ (slot x)) := by
  classical
  let _ : Fintype ι := Fintype.ofEquiv (Fin N) slot.symm
  rw [map_sum]
  have hstep : ∀ σ : Equiv.Perm (Fin N),
      PiTensorProduct.map (fun _ : ι ↦ f) ((Equiv.Perm.sign σ : ℤ) •
        PiTensorProduct.tprod R (s := fun _ : ι ↦ M) fun x ↦ v (σ (slot x))) =
      ∑ τ : ι → Fin N, (((Equiv.Perm.sign σ : ℤ) : R) * ∏ x : ι, g (τ x) (σ (slot x))) •
        PiTensorProduct.tprod R (s := fun _ : ι ↦ M) fun x ↦ v (τ x) := fun σ ↦ by
    rw [← Int.cast_smul_eq_zsmul R, map_smul, PiTensorProduct.map_tprod]
    simp_rw [hfv, MultilinearMap.map_sum, Finset.smul_sum, MultilinearMap.map_smul_univ,
      RingHom.id_apply, smul_smul]
  simp_rw [hstep]; rw [Finset.sum_comm]
  have hdet : ∀ τ : ι → Fin N,
      (∑ σ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : R) * ∏ x : ι, g (τ x) (σ (slot x))) •
          PiTensorProduct.tprod R (s := fun _ : ι ↦ M) fun x ↦ v (τ x)) =
      (g.submatrix (τ ∘ slot.symm) id).det •
        PiTensorProduct.tprod R (s := fun _ : ι ↦ M) fun x ↦ v (τ x) := fun τ ↦ by
    rw [← Finset.sum_smul, ← Matrix.det_transpose, Matrix.det_apply]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← slot.symm.prod_comp, Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_eq_mul]; simp
  simp_rw [hdet, Finset.smul_sum]
  have hsmul : ∀ π : Equiv.Perm (Fin N),
      g.det • (Equiv.Perm.sign π : ℤ) •
        PiTensorProduct.tprod R (s := fun _ : ι ↦ M) (fun x ↦ v (π (slot x))) =
      (g.submatrix ((fun x ↦ π (slot x)) ∘ slot.symm) id).det •
        PiTensorProduct.tprod R (s := fun _ : ι ↦ M) (fun x ↦ v (π (slot x))) := fun π ↦ by
    rw [← Int.cast_smul_eq_zsmul R, smul_smul,
      show (fun x ↦ π (slot x)) ∘ slot.symm = ⇑π by funext k; simp, Matrix.det_permute, mul_comm]
  symm
  refine Finset.sum_bij_ne_zero (fun σ _ _ ↦ fun x ↦ σ (slot x)) (fun _ _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ _ _ h ↦ Equiv.ext fun k ↦ by simpa using congrFun h (slot.symm k)) ?_
    (fun σ _ _ ↦ hsmul σ)
  intro τ _ hne
  have hinj : Function.Injective (τ ∘ slot.symm) := by
    by_contra hnot; obtain ⟨k₁, k₂, hfk, hne_k⟩ := Function.not_injective_iff.mp hnot
    have hrow : (g.submatrix (τ ∘ slot.symm) id) k₁ = (g.submatrix (τ ∘ slot.symm) id) k₂ :=
      funext fun l ↦ congrArg (fun i ↦ g i l) hfk
    rw [Matrix.det_zero_of_row_eq hne_k hrow, zero_smul] at hne; exact hne rfl
  let π := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  have hτ : (fun x ↦ π (slot x)) = τ := funext fun x ↦ by simp [π]
  exact ⟨π, Finset.mem_univ _, fun hz ↦ hne (by rw [← hτ, ← hsmul π, hz]), hτ⟩

/-- Simultaneous change of basis `|j, e⟩ ↦ ∑_i g_{i,j} |i, e⟩` multiplies `ketBlack` by `g.det`. -/
theorem map_ketBlack_eq_det_smul (hB : ∀ b : Γ.B, Γ.blackDegree b = N) (cil : Ciliation Γ)
    (b : Γ.B) (g : Matrix (Fin N) (Fin N) R) :
    PiTensorProduct.map (fun _ : IncidentBlack Γ b ↦ g.mulVecLin) (ketBlack hB cil b) =
      g.det • ketBlack hB cil b :=
  map_antisym_tprod_eq_det_smul ((cil.blackOrder b).symm.trans (finCongr (hB b)))
    (fun i ↦ Pi.single (M := fun _ : Fin N ↦ R) i 1) g.mulVecLin g
    (fun _ ↦ by ext k; simp [Pi.single_apply])

/-- Simultaneous dual change of basis `⟨j, e| ↦ ∑_i g_{i,j} ⟨i, e|` scales `braWhite` by `g.det`. -/
theorem map_braWhite_eq_det_smul (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ)
    (w : Γ.W) (g : Matrix (Fin N) (Fin N) R) :
    PiTensorProduct.map (fun _ : IncidentWhite Γ w ↦ (gᵀ.mulVecLin).dualMap)
      (braWhite hW cil w) = g.det • braWhite hW cil w :=
  map_antisym_tprod_eq_det_smul ((cil.whiteOrder w).symm.trans (finCongr (hW w)))
    (fun i ↦ LinearMap.proj (R := R) (φ := fun _ : Fin N ↦ R) i) (gᵀ.mulVecLin).dualMap g
    (fun _ ↦ (Pi.basisFun R (Fin N)).ext fun _ ↦ by
      simp [Pi.basisFun_apply, LinearMap.sum_apply, Pi.single_apply])

/-- Two-sided vertex gauge action `Φ' e = gB(blackEnd e) * Φ e * gW(whiteEnd e)`. -/
def gaugeConnection (gB : Γ.B → Matrix (Fin N) (Fin N) R) (gW : Γ.W → Matrix (Fin N) (Fin N) R)
    (Φ : GraphConnection Γ N R) : GraphConnection Γ N R :=
  fun e ↦ gB (Γ.blackEnd e) * Φ e * gW (Γ.whiteEnd e)

theorem gaugeConnection_def (gB : Γ.B → Matrix (Fin N) (Fin N) R)
    (gW : Γ.W → Matrix (Fin N) (Fin N) R) (Φ : GraphConnection Γ N R) :
    gaugeConnection gB gW Φ = fun e ↦ gB (Γ.blackEnd e) * Φ e * gW (Γ.whiteEnd e) := by rfl

/-- Single-vertex black gauge action multiplying incident edges at `b₀` on the left by `g`. -/
def gaugeBlack (g : Matrix (Fin N) (Fin N) R) (b₀ : Γ.B) (Φ : GraphConnection Γ N R) :
    GraphConnection Γ N R :=
  gaugeConnection (fun b ↦ if b = b₀ then g else 1) (fun _ ↦ 1) Φ

/-- Single-vertex white gauge action multiplying incident edges at `w₀` on the right by `g`. -/
def gaugeWhite (g : Matrix (Fin N) (Fin N) R) (w₀ : Γ.W) (Φ : GraphConnection Γ N R) :
    GraphConnection Γ N R :=
  gaugeConnection (fun _ ↦ 1) (fun w ↦ if w = w₀ then g else 1) Φ

private lemma dualDistrib_map_apply {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (f : ∀ i, M i →ₗ[R] M i)
    (z : ⨂[R] i, Module.Dual R (M i)) (t : ⨂[R] i, M i) :
    PiTensorProduct.dualDistrib z (PiTensorProduct.map f t) =
      PiTensorProduct.dualDistrib (PiTensorProduct.map (fun i ↦ (f i).dualMap) z) t := by
  let _ := Fintype.ofFinite ι
  induction z using PiTensorProduct.induction_on with
  | smul_tprod _ _ =>
    induction t using PiTensorProduct.induction_on with
    | smul_tprod _ _ => simp [PiTensorProduct.dualDistrib_apply]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- **Two-sided vertex gauge scaling of `webTrace`** (`main.tex:250–266`). -/
theorem webTrace_gaugeConnection (hB : ∀ b : Γ.B, Γ.blackDegree b = N)
    (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ)
    (gB : Γ.B → Matrix (Fin N) (Fin N) R) (gW : Γ.W → Matrix (Fin N) (Fin N) R)
    (Φ : GraphConnection Γ N R) :
    webTrace hB hW cil (gaugeConnection gB gW Φ) =
      (∏ b : Γ.B, (gB b).det) * (∏ w : Γ.W, (gW w).det) * webTrace hB hW cil Φ := by
  have hket : PiTensorProduct.map (fun e : Γ.E ↦ (gB (Γ.blackEnd e))ᵀ.mulVecLin)
      (globalKet hB cil) = (∏ b : Γ.B, (gB b).det) • globalKet hB cil := by
    rw [globalKet_def]; simp only [blackVertexTensorEquiv, LinearEquiv.trans_apply]
    change PiTensorProduct.map (fun e ↦ (gB ((sigmaFiberEquiv Γ.blackEnd).symm e).1)ᵀ.mulVecLin) _
      = _
    rw [PiTensorProduct.map_reindex (fun p : Σ b : Γ.B, IncidentBlack Γ b ↦ (gB p.1)ᵀ.mulVecLin),
      ← PiTensorProduct.sigmaEquiv_map (fun (b : Γ.B) (_ : IncidentBlack Γ b) ↦ (gB b)ᵀ.mulVecLin),
      PiTensorProduct.map_tprod]
    simp_rw [map_ketBlack_eq_det_smul, Matrix.det_transpose]
    rw [MultilinearMap.map_smul_univ]; simp_rw [RingHom.id_apply]; rw [map_smul, map_smul]
  have hbra : PiTensorProduct.map (fun e : Γ.E ↦ ((gW (Γ.whiteEnd e))ᵀ.mulVecLin).dualMap)
      (globalBraTensor hW cil) = (∏ w : Γ.W, (gW w).det) • globalBraTensor hW cil := by
    simp only [globalBraTensor, whiteVertexTensorEquiv, LinearEquiv.trans_apply]
    change PiTensorProduct.map
      (fun e ↦ ((gW ((sigmaFiberEquiv Γ.whiteEnd).symm e).1)ᵀ.mulVecLin).dualMap) _ = _
    rw [PiTensorProduct.map_reindex
        (fun p : Σ w : Γ.W, IncidentWhite Γ w ↦ ((gW p.1)ᵀ.mulVecLin).dualMap),
      ← PiTensorProduct.sigmaEquiv_map
        (fun (w : Γ.W) (_ : IncidentWhite Γ w) ↦ ((gW w)ᵀ.mulVecLin).dualMap),
      PiTensorProduct.map_tprod]
    simp_rw [map_braWhite_eq_det_smul]
    rw [MultilinearMap.map_smul_univ]; simp_rw [RingHom.id_apply]; rw [map_smul, map_smul]
  have hedge : edgeTensorAction (gaugeConnection gB gW Φ) =
      (PiTensorProduct.map fun e : Γ.E ↦ (gW (Γ.whiteEnd e))ᵀ.mulVecLin) ∘ₗ
        edgeTensorAction Φ ∘ₗ
        (PiTensorProduct.map fun e : Γ.E ↦ (gB (Γ.blackEnd e))ᵀ.mulVecLin) := by
    rw [edgeTensorAction_def, edgeTensorAction_def, ← PiTensorProduct.map_comp,
      ← PiTensorProduct.map_comp]
    congr 1; funext e; simp [gaugeConnection, Matrix.transpose_mul, Matrix.mulVecLin_mul]
  rw [webTrace_def, hedge, LinearMap.comp_apply, LinearMap.comp_apply, globalBra_def,
    dualDistrib_map_apply, hbra, hket, map_smul, map_smul, LinearMap.smul_apply, map_smul,
    smul_eq_mul, smul_eq_mul, ← globalBra_def, ← webTrace_def]; ring

/-- Single black vertex gauge scaling (`main.tex:264`). -/
theorem webTrace_gaugeBlack (hB : ∀ b : Γ.B, Γ.blackDegree b = N)
    (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ)
    (g : Matrix (Fin N) (Fin N) R) (b₀ : Γ.B) (Φ : GraphConnection Γ N R) :
    webTrace hB hW cil (gaugeBlack g b₀ Φ) = g.det * webTrace hB hW cil Φ := by
  rw [gaugeBlack, webTrace_gaugeConnection hB hW cil,
    Finset.prod_eq_single b₀ (fun _ _ hb ↦ by simp [hb])
      (fun h ↦ absurd (Finset.mem_univ b₀) h)]
  simp

/-- Single white vertex gauge scaling (`main.tex:264`). -/
theorem webTrace_gaugeWhite (hB : ∀ b : Γ.B, Γ.blackDegree b = N)
    (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ)
    (g : Matrix (Fin N) (Fin N) R) (w₀ : Γ.W) (Φ : GraphConnection Γ N R) :
    webTrace hB hW cil (gaugeWhite g w₀ Φ) = g.det * webTrace hB hW cil Φ := by
  rw [gaugeWhite, webTrace_gaugeConnection hB hW cil,
    Finset.prod_eq_single w₀ (fun _ _ hw ↦ by simp [hw])
      (fun h ↦ absurd (Finset.mem_univ w₀) h)]
  simp

/-- **`SL_N` gauge invariance of `webTrace`** (`main.tex:266`). -/
theorem webTrace_gaugeConnection_slN (hB : ∀ b : Γ.B, Γ.blackDegree b = N)
    (hW : ∀ w : Γ.W, Γ.whiteDegree w = N) (cil : Ciliation Γ)
    (gB : Γ.B → Matrix (Fin N) (Fin N) R) (gW : Γ.W → Matrix (Fin N) (Fin N) R)
    (hgB : ∀ b : Γ.B, (gB b).det = 1) (hgW : ∀ w : Γ.W, (gW w).det = 1)
    (Φ : GraphConnection Γ N R) :
    webTrace hB hW cil (gaugeConnection gB gW Φ) = webTrace hB hW cil Φ := by
  rw [webTrace_gaugeConnection hB hW cil, Finset.prod_eq_one fun b _ ↦ hgB b,
    Finset.prod_eq_one fun w _ ↦ hgW w, one_mul, one_mul]

end RegularWebTrace

end Papers.arxiv_2408_12066
end
