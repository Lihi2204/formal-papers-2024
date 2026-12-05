module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis Hartonas, "Distribution-Free
   Normal Modal Logics", arXiv:2412.15736 (v1), https://arxiv.org/abs/2412.15736v1, DOI:
   https://doi.org/10.3390/logics3020003. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15736.Frames
public import Papers.arxiv_2412_15736.Logics

/-!
# Relational Semantics and Soundness for Minimal Modal Logics

Modal sorted residuated frames, derived Galois relations (`T'`, `R^{∂11}`, `R^{111}`, `R'_□`,
`R''_□`, `R'_◇`, `R''_◇`), powerset and Galois operators for implication, necessity, and
possibility, satisfaction and co-satisfaction relations, and soundness of the minimal
single-operator logics (`Λ^→`, `Λ_□`, `Λ_◇`) and their fusion `Λ^→_{□◇}` from Chrysafis
Hartonas, *Distribution-Free Normal Modal Logics* (`arXiv:2412.15736v1`).

## Main definitions and results

* `ModalFrame`, `impArgs`, `ModalFrame.RBox`, `ModalFrame.RDia`, `ModalFrame.TImp`,
  `ModalFrame.ofRels`: modal frames, named relations, and constructor.
* `ModalFrame.TPrime`, `ModalFrame.RPerm`, `ModalFrame.R111`, `ModalFrame.RBoxPrime`,
  `ModalFrame.RBoxDoublePrime`, `ModalFrame.RDiaPrime`, `ModalFrame.RDiaDoublePrime`: derived
  Galois relations, smoothness/extent/intent lemmas, and monotonicity.
* `ModalFrame.toImplicativeModalLattice`, `ModalFrame.impOp`, `ModalFrame.boxOp`,
  `ModalFrame.diaOp`, `ModalFrame.arrowImgOp`, `ModalFrame.arrowGaloisOp`,
  `ModalFrame.downArrowPow`, `ModalFrame.odotOp`, `ModalFrame.impPowOp`, `ModalFrame.overtOp`,
  `ModalFrame.boxImgOp`, `ModalFrame.boxPowOp`, `ModalFrame.diaImgOp`, `ModalFrame.dualBoxOp`,
  `ModalFrame.dualBoxPowOp`: complex algebra and powerset/Galois operators.
* `impOp_iSup_iInf`, `impOp_eq_biInf_gamma_open`, `mem_impOp_gamma_open_iff`,
  `mem_impOp_iff_TPrime`, `overtOp_le_iff_le_impOp`, `extent_impOp_eq_impPowOp`,
  `mem_impOp_iff_R111`, `overtOp_eq_downArrow_polar`, `extent_boxOp_eq_boxPowOp`,
  `mem_boxOp_iff`, `boxOp_iInf`, `extent_dualBoxOp_eq_dualBoxPowOp`, `mem_intent_diaOp_iff`,
  `diaOp_iSup`, `dualBoxOp_swap_eq_diaOp_swap`: residuation and restriction characterizations.
* `ModalModel`, `ModalModel.interp`, `ModalModel.satisfies`, `ModalModel.cosatisfies`,
  `ValidSequentInModalModel`, `ValidSequentInModalFrame`, `impSimType`, `boxSimType`,
  `diaSimType`, `soundness_for_implication`, `soundness_for_box`, `soundness_for_diamond`,
  `soundness_fusion_modal`, `soundness_modal_ext`: relational satisfaction and soundness.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_15736

universe u

/-! ### Modal frames, relation accessors, smoothness, and constructor -/

/-- A separated, smooth sorted residuated frame for `modalSimType` (`R_□`, `R_◇`, `T`). -/
abbrev ModalFrame := SortedFrame.{u, 0} modalSimType

/-- Pack a state `x : F.Z₁` and co-state `v : F.ZDual` into the dependent argument tuple of
`modalSimType .imp`. -/
@[expose] def impArgs (F : PolarityFrame.{u}) (x : F.Z₁) (v : F.ZDual) :
    (k : Fin (modalSimType .imp).arity) → F.SortCarrier ((modalSimType .imp).input k)
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => v
@[simp] theorem impArgs_zero (F : PolarityFrame.{u}) (x : F.Z₁) (v : F.ZDual) :
    impArgs F x v 0 = x := rfl
@[simp] theorem impArgs_one (F : PolarityFrame.{u}) (x : F.Z₁) (v : F.ZDual) :
    impArgs F x v 1 = v := rfl

private theorem impArgs_eq_tuple {F : PolarityFrame.{u}}
    (u : (k : Fin (modalSimType .imp).arity) → F.SortCarrier ((modalSimType .imp).input k)) :
    u = impArgs F (u 0) (u 1) := by funext ⟨k, _⟩; match k with | 0 => rfl | 1 => rfl
private theorem update_impArgs_zero (F : PolarityFrame.{u}) (x x' : F.Z₁) (v : F.ZDual) :
    Function.update (impArgs F x v) 0 x' = impArgs F x' v := by
  funext ⟨k, _⟩; match k with
  | 0 => simp [impArgs] | 1 => simp [Function.update, Fin.ext_iff, impArgs]
private theorem update_impArgs_one (F : PolarityFrame.{u}) (x : F.Z₁) (v v' : F.ZDual) :
    Function.update (impArgs F x v) 1 v' = impArgs F x v' := by
  funext ⟨k, _⟩; match k with
  | 0 => simp [Function.update, Fin.ext_iff, impArgs] | 1 => simp [impArgs]
private theorem fun_fin1_eq {α : Sort*} (u : Fin 1 → α) : u = fun _ => u 0 :=
  funext fun k => congrArg u (Subsingleton.elim k 0)

/-- An extent of `Function.swap F.upv` is equivalently an intent of `F.upv`. -/
theorem isExtent_swap_iff_isIntent {F : PolarityFrame.{u}} {V : Set F.ZDual} :
    Order.IsExtent (Function.swap F.upv) V ↔ Order.IsIntent F.upv V := by
  rw [Order.isExtent_iff, Order.isIntent_iff, upperPolar_swap, lowerPolar_swap]

namespace ModalFrame

section Relations
variable (F : ModalFrame.{u})

/-- Necessity frame relation `R_□ ⊆ Z∂ × Z∂`. -/
def RBox (y v : F.ZDual) : Prop := F.rel .box y (fun _ => v)
theorem RBox_def : F.RBox = fun y v => F.rel .box y (fun _ => v) := by
  funext y v; exact propext Iff.rfl
theorem RBox_iff (y v : F.ZDual) : F.RBox y v ↔ F.rel .box y (fun _ => v) := Iff.rfl
/-- Possibility frame relation `R_◇ ⊆ Z₁ × Z₁`. -/
def RDia (z x : F.Z₁) : Prop := F.rel .dia z (fun _ => x)
theorem RDia_def : F.RDia = fun z x => F.rel .dia z (fun _ => x) := by
  funext z x; exact propext Iff.rfl
theorem RDia_iff (z x : F.Z₁) : F.RDia z x ↔ F.rel .dia z (fun _ => x) := Iff.rfl
/-- Implication frame relation `T^{∂1∂} ⊆ Z∂ × (Z₁ × Z∂)`. -/
def TImp (y : F.ZDual) (x : F.Z₁) (v : F.ZDual) : Prop :=
  F.rel .imp y (impArgs F.toPolarityFrame x v)
theorem TImp_def : F.TImp = fun y x v => F.rel .imp y (impArgs F.toPolarityFrame x v) := by
  funext y x v; exact propext Iff.rfl
theorem TImp_iff (y : F.ZDual) (x : F.Z₁) (v : F.ZDual) :
    F.TImp y x v ↔ F.rel .imp y (impArgs F.toPolarityFrame x v) := Iff.rfl

/-! ### Derived Galois relations and double duals -/

/-- Galois dual relation `T' = T^{11∂}` of `T^{∂1∂}`: `x T' z v ↔ ∀ y, y T z v → x ⊥ y`. -/
def TPrime (x z : F.Z₁) (v : F.ZDual) : Prop := ∀ y, F.TImp y z v → F.upv x y
theorem TPrime_def : F.TPrime = fun x z v => ∀ y, F.TImp y z v → F.upv x y := by
  funext x z v; exact propext Iff.rfl
theorem TPrime_iff (x z : F.Z₁) (v : F.ZDual) :
    F.TPrime x z v ↔ ∀ y, F.TImp y z v → F.upv x y := Iff.rfl
/-- Argument-permuted relation `R^{∂11}`: `v R^{∂11} z x ↔ x T' z v`. -/
def RPerm (v : F.ZDual) (z x : F.Z₁) : Prop := F.TPrime x z v
theorem RPerm_def : F.RPerm = fun v z x => F.TPrime x z v := by
  funext v z x; exact propext Iff.rfl
theorem RPerm_iff (v : F.ZDual) (z x : F.Z₁) : F.RPerm v z x ↔ F.TPrime x z v := Iff.rfl
/-- Ternary relation `R^{111}` on `Z₁`: Galois dual of `R^{∂11}`. -/
def R111 (u z x : F.Z₁) : Prop := ∀ v, F.RPerm v z x → F.upv u v
theorem R111_def : F.R111 = fun u z x => ∀ v, F.RPerm v z x → F.upv u v := by
  funext u z x; exact propext Iff.rfl
theorem R111_iff (u z x : F.Z₁) : F.R111 u z x ↔ ∀ v, F.RPerm v z x → F.upv u v := Iff.rfl
/-- Galois dual relation `R'_□ ⊆ Z₁ × Z∂` of `R_□`. -/
def RBoxPrime (x : F.Z₁) (v : F.ZDual) : Prop := ∀ y, F.RBox y v → F.upv x y
theorem RBoxPrime_def : F.RBoxPrime = fun x v => ∀ y, F.RBox y v → F.upv x y := by
  funext x v; exact propext Iff.rfl
theorem RBoxPrime_iff (x : F.Z₁) (v : F.ZDual) :
    F.RBoxPrime x v ↔ ∀ y, F.RBox y v → F.upv x y := Iff.rfl
/-- Double dual relation `R''_□ ⊆ Z₁ × Z₁` of `R_□`: `x R''_□ z ↔ ∀ v, x R'_□ v → z ⊥ v`. -/
def RBoxDoublePrime (x z : F.Z₁) : Prop := ∀ v, F.RBoxPrime x v → F.upv z v
theorem RBoxDoublePrime_def :
    F.RBoxDoublePrime = fun x z => ∀ v, F.RBoxPrime x v → F.upv z v := by
  funext x z; exact propext Iff.rfl
theorem RBoxDoublePrime_iff (x z : F.Z₁) :
    F.RBoxDoublePrime x z ↔ ∀ v, F.RBoxPrime x v → F.upv z v := Iff.rfl
/-- Galois dual relation `R'_◇ ⊆ Z∂ × Z₁` of `R_◇`. -/
def RDiaPrime (y : F.ZDual) (z : F.Z₁) : Prop := ∀ w, F.RDia w z → F.upv w y
theorem RDiaPrime_def : F.RDiaPrime = fun y z => ∀ w, F.RDia w z → F.upv w y := by
  funext y z; exact propext Iff.rfl
theorem RDiaPrime_iff (y : F.ZDual) (z : F.Z₁) :
    F.RDiaPrime y z ↔ ∀ w, F.RDia w z → F.upv w y := Iff.rfl
/-- Double dual relation `R''_◇ ⊆ Z∂ × Z∂` of `R_◇`: `y R''_◇ v ↔ ∀ z, y R'_◇ z → z ⊥ v`. -/
def RDiaDoublePrime (y v : F.ZDual) : Prop := ∀ z, F.RDiaPrime y z → F.upv z v
theorem RDiaDoublePrime_def :
    F.RDiaDoublePrime = fun y v => ∀ z, F.RDiaPrime y z → F.upv z v := by
  funext y v; exact propext Iff.rfl
theorem RDiaDoublePrime_iff (y v : F.ZDual) :
    F.RDiaDoublePrime y v ↔ ∀ z, F.RDiaPrime y z → F.upv z v := Iff.rfl

/-! ### Link to `galoisDualRel`, smoothness lemmas, and monotonicity -/

theorem galoisDualRel_box_iff (x : F.Z₁) (v : Fin 1 → F.ZDual) :
    galoisDualRel (F.rel .box) x v ↔ F.RBoxPrime x (v 0) :=
  ((galoisDualRel_iff (F.rel .box) x v).trans
    ⟨fun h y hy => h y (by rw [fun_fin1_eq v]; exact (F.RBox_iff y (v 0)).mp hy),
     fun h y hy => h y ((F.RBox_iff y (v 0)).mpr (by rwa [← fun_fin1_eq v]))⟩).trans
    (F.RBoxPrime_iff x (v 0)).symm
theorem galoisDualRel_dia_iff (y : F.ZDual) (z : Fin 1 → F.Z₁) :
    galoisDualRel (F.rel .dia) y z ↔ F.RDiaPrime y (z 0) :=
  ((galoisDualRel_iff (F.rel .dia) y z).trans
    ⟨fun h w hw => h w (by rw [fun_fin1_eq z]; exact (F.RDia_iff w (z 0)).mp hw),
     fun h w hw => h w ((F.RDia_iff w (z 0)).mpr (by rwa [← fun_fin1_eq z]))⟩).trans
    (F.RDiaPrime_iff y (z 0)).symm
theorem galoisDualRel_imp_iff (x : F.Z₁)
    (u : (k : Fin (modalSimType .imp).arity) → F.SortCarrier ((modalSimType .imp).input k)) :
    galoisDualRel (F.rel .imp) x u ↔ F.TPrime x (u 0) (u 1) :=
  ((galoisDualRel_iff (F.rel .imp) x u).trans
    ⟨fun h y hy => h y (by rw [impArgs_eq_tuple u]; exact (F.TImp_iff y (u 0) (u 1)).mp hy),
     fun h y hy => h y ((F.TImp_iff y (u 0) (u 1)).mpr (by rwa [← impArgs_eq_tuple u]))⟩).trans
    (F.TPrime_iff x (u 0) (u 1)).symm

/-- Output section `{x | x R'_□ v}` is a Galois extent of `Z₁`. -/
theorem isExtent_RBoxPrime_left (v : F.ZDual) : Order.IsExtent F.upv {x | F.RBoxPrime x v} := by
  have heq : {x | F.RBoxPrime x v} = lowerPolar F.upv {y | F.RBox y v} :=
    Set.ext fun _ => by simp only [Set.mem_ofPred_eq, RBoxPrime_iff, mem_lowerPolar_iff]
  rw [heq]; exact Order.isExtent_lowerPolar
/-- Smoothness of `R_□`: the right section `{v | x R'_□ v}` is a Galois intent of `Z∂`. -/
theorem isIntent_RBoxPrime_right (x : F.Z₁) : Order.IsIntent F.upv {v | F.RBoxPrime x v} := by
  have hs := (isSmooth_iff (F.rel .box)).mp (F.smooth .box) 0 x
    (fun _ => Classical.choice F.nonemptyDual)
  have heq : relDualSection (F.rel .box) 0 x (fun _ => Classical.choice F.nonemptyDual) =
      {v | F.RBoxPrime x v} := Set.ext fun v =>
    (mem_relDualSection_iff (F.rel .box) 0 x _ v).trans ((F.galoisDualRel_box_iff x _).trans
      (by simp))
  rw [heq] at hs; exact isExtent_swap_iff_isIntent.mp hs
/-- The double dual section `{z | x R''_□ z}` is a Galois extent of `Z₁`. -/
theorem isExtent_RBoxDoublePrime (x : F.Z₁) :
    Order.IsExtent F.upv {z | F.RBoxDoublePrime x z} := by
  have heq : {z | F.RBoxDoublePrime x z} = lowerPolar F.upv {v | F.RBoxPrime x v} :=
    Set.ext fun _ => by simp only [Set.mem_ofPred_eq, RBoxDoublePrime_iff, mem_lowerPolar_iff]
  rw [heq]; exact Order.isExtent_lowerPolar
/-- Output section `{y | y R'_◇ z}` is a Galois intent of `Z∂`. -/
theorem isIntent_RDiaPrime_left (z : F.Z₁) : Order.IsIntent F.upv {y | F.RDiaPrime y z} := by
  have heq : {y | F.RDiaPrime y z} = upperPolar F.upv {w | F.RDia w z} :=
    Set.ext fun _ => by simp only [Set.mem_ofPred_eq, RDiaPrime_iff, mem_upperPolar_iff]
  rw [heq]; exact Order.isIntent_upperPolar
/-- Smoothness of `R_◇`: the right section `{z | y R'_◇ z}` is a Galois extent of `Z₁`. -/
theorem isExtent_RDiaPrime_right (y : F.ZDual) : Order.IsExtent F.upv {z | F.RDiaPrime y z} := by
  have hs := (isSmooth_iff (F.rel .dia)).mp (F.smooth .dia) 0 y
    (fun _ => Classical.choice F.nonempty₁)
  have heq : relDualSection (F.rel .dia) 0 y (fun _ => Classical.choice F.nonempty₁) =
      {z | F.RDiaPrime y z} := Set.ext fun z =>
    (mem_relDualSection_iff (F.rel .dia) 0 y _ z).trans ((F.galoisDualRel_dia_iff y _).trans
      (by simp))
  rwa [heq] at hs
/-- The double dual section `{v | y R''_◇ v}` is a Galois intent of `Z∂`. -/
theorem isIntent_RDiaDoublePrime (y : F.ZDual) :
    Order.IsIntent F.upv {v | F.RDiaDoublePrime y v} := by
  have heq : {v | F.RDiaDoublePrime y v} = upperPolar F.upv {z | F.RDiaPrime y z} :=
    Set.ext fun _ => by simp only [Set.mem_ofPred_eq, RDiaDoublePrime_iff, mem_upperPolar_iff]
  rw [heq]; exact Order.isIntent_upperPolar
/-- The double dual section `{v | y R''_◇ v}` is a Galois extent of `Function.swap F.upv`. -/
theorem isExtent_RDiaDoublePrime (y : F.ZDual) :
    Order.IsExtent (Function.swap F.upv) {v | F.RDiaDoublePrime y v} :=
  isExtent_swap_iff_isIntent.mpr (F.isIntent_RDiaDoublePrime y)
/-- Output section `{x | x T' z v}` is a Galois extent of `Z₁`. -/
theorem isExtent_TPrime_first (z : F.Z₁) (v : F.ZDual) :
    Order.IsExtent F.upv {x | F.TPrime x z v} := by
  have heq : {x | F.TPrime x z v} = lowerPolar F.upv {y | F.TImp y z v} :=
    Set.ext fun _ => by simp only [Set.mem_ofPred_eq, TPrime_iff, mem_lowerPolar_iff]
  rw [heq]; exact Order.isExtent_lowerPolar
/-- Smoothness of `T` in its first input: `{z | x T' z v}` is a Galois extent of `Z₁`. -/
theorem isExtent_TPrime_second (x : F.Z₁) (v : F.ZDual) :
    Order.IsExtent F.upv {z | F.TPrime x z v} := by
  have hs := (isSmooth_iff (F.rel .imp)).mp (F.smooth .imp) 0 x
    (impArgs F.toPolarityFrame (Classical.choice F.nonempty₁) v)
  have heq : relDualSection (F.rel .imp) 0 x
      (impArgs F.toPolarityFrame (Classical.choice F.nonempty₁) v) = {z | F.TPrime x z v} := by
    ext z; refine (mem_relDualSection_iff (F.rel .imp) 0 x _ z).trans ?_
    rw [update_impArgs_zero]; exact (F.galoisDualRel_imp_iff x _).trans (by simp)
  rwa [heq] at hs
/-- Smoothness of `T` in its second input: `{v | x T' z v}` is a Galois intent of `Z∂`. -/
theorem isIntent_TPrime_third (x z : F.Z₁) : Order.IsIntent F.upv {v | F.TPrime x z v} := by
  have hs := (isSmooth_iff (F.rel .imp)).mp (F.smooth .imp) 1 x
    (impArgs F.toPolarityFrame z (Classical.choice F.nonemptyDual))
  have heq : relDualSection (F.rel .imp) 1 x
      (impArgs F.toPolarityFrame z (Classical.choice F.nonemptyDual)) = {v | F.TPrime x z v} := by
    ext v; refine (mem_relDualSection_iff (F.rel .imp) 1 x _ v).trans ?_
    rw [update_impArgs_one]; exact (F.galoisDualRel_imp_iff x _).trans (by simp)
  rw [heq] at hs; exact isExtent_swap_iff_isIntent.mp hs
/-- The section `{u | u R^{111} z x}` is a Galois extent of `Z₁`. -/
theorem isExtent_R111 (z x : F.Z₁) : Order.IsExtent F.upv {u | F.R111 u z x} := by
  have heq : {u | F.R111 u z x} = lowerPolar F.upv {v | F.RPerm v z x} :=
    Set.ext fun _ => by simp only [Set.mem_ofPred_eq, R111_iff, mem_lowerPolar_iff]
  rw [heq]; exact Order.isExtent_lowerPolar

/-- `T'` is monotone in its first argument with respect to `le₁`. -/
theorem TPrime_mono_first {x₁ x₂ : F.Z₁} (hx : F.le₁ x₁ x₂) {z : F.Z₁} {v : F.ZDual}
    (h : F.TPrime x₁ z v) : F.TPrime x₂ z v := fun y hy => (F.le₁_iff x₁ x₂).mp hx y (h y hy)
/-- `T'` is monotone in its second argument with respect to `le₁`. -/
theorem TPrime_mono_second {z₁ z₂ : F.Z₁} (hz : F.le₁ z₁ z₂) {x : F.Z₁} {v : F.ZDual}
    (h : F.TPrime x z₁ v) : F.TPrime x z₂ v :=
  F.mem_extent_of_sortLe (s := .one)
    (G := Concept.ofIsExtent F.upv {z | F.TPrime x z v} (F.isExtent_TPrime_second x v))
    ((F.sortLe_one z₁ z₂).mpr hz) h
/-- `T'` is monotone in its third argument with respect to `leDual`. -/
theorem TPrime_mono_third {v₁ v₂ : F.ZDual} (hv : F.leDual v₁ v₂) {x z : F.Z₁}
    (h : F.TPrime x z v₁) : F.TPrime x z v₂ :=
  F.mem_extent_of_sortLe (s := .dual)
    (G := Concept.ofIsExtent (Function.swap F.upv) {v | F.TPrime x z v}
      (isExtent_swap_iff_isIntent.mpr (F.isIntent_TPrime_third x z)))
    ((F.sortLe_dual v₁ v₂).mpr hv) h
/-- `R^{111}` is antitone in its second and third arguments with respect to `le₁`. -/
theorem R111_anti_second_third {u z₁ z₂ x₁ x₂ : F.Z₁}
    (hz : F.le₁ z₁ z₂) (hx : F.le₁ x₁ x₂) (h : F.R111 u z₂ x₂) : F.R111 u z₁ x₁ :=
  fun v hv => h v (F.TPrime_mono_first hx (F.TPrime_mono_second hz hv))
/-- `R^{111}` is monotone in its first argument with respect to `le₁`. -/
theorem R111_mono_first {u₁ u₂ z x : F.Z₁} (hu : F.le₁ u₁ u₂) (h : F.R111 u₁ z x) :
    F.R111 u₂ z x := fun v hv => (F.le₁_iff u₁ u₂).mp hu v (h v hv)

end Relations

/-- Construct a `ModalFrame` from a separated `PolarityFrame` and plain relations `rBox`, `rDia`,
and `tImp` satisfying direct smoothness conditions. -/
@[expose] def ofRels (P : PolarityFrame.{u}) (hSep : P.IsSeparated)
    (rBox : P.ZDual → P.ZDual → Prop) (rDia : P.Z₁ → P.Z₁ → Prop)
    (tImp : P.ZDual → P.Z₁ → P.ZDual → Prop)
    (hBox : ∀ x : P.Z₁, Order.IsIntent P.upv {v | ∀ y, rBox y v → P.upv x y})
    (hDia : ∀ y : P.ZDual, Order.IsExtent P.upv {z | ∀ w, rDia w z → P.upv w y})
    (hImp₁ : ∀ (x : P.Z₁) (v : P.ZDual),
      Order.IsExtent P.upv {z | ∀ y, tImp y z v → P.upv x y})
    (hImp₂ : ∀ (x z : P.Z₁),
      Order.IsIntent P.upv {v | ∀ y, tImp y z v → P.upv x y}) : ModalFrame.{u} where
  toPolarityFrame := P
  separated := hSep
  rel
    | .box => fun y u => rBox y (u 0)
    | .dia => fun z u => rDia z (u 0)
    | .imp => fun y u => tImp y (u 0) (u 1)
  smooth
    | .box => (isSmooth_iff (F := P) (d := modalSimType .box) (fun y u => rBox y (u 0))).mpr <|
        fun k x u => by
          have hk : k = 0 := Subsingleton.elim k 0; subst hk
          have heq : relDualSection (F := P) (d := modalSimType .box)
              (fun y v => rBox y (v 0)) 0 x u = {v | ∀ y, rBox y v → P.upv x y} :=
            Set.ext fun v => (mem_relDualSection_iff _ 0 x u v).trans <|
              (galoisDualRel_iff (F := P) (d := modalSimType .box)
                (fun y w => rBox y (w 0)) x (Function.update u 0 v)).trans (by simp)
          rw [heq]; exact isExtent_swap_iff_isIntent.mpr (hBox x)
    | .dia => (isSmooth_iff (F := P) (d := modalSimType .dia) (fun z u => rDia z (u 0))).mpr <|
        fun k y u => by
          have hk : k = 0 := Subsingleton.elim k 0; subst hk
          have heq : relDualSection (F := P) (d := modalSimType .dia)
              (fun z w => rDia z (w 0)) 0 y u = {z | ∀ w, rDia w z → P.upv w y} :=
            Set.ext fun z => (mem_relDualSection_iff _ 0 y u z).trans <|
              (galoisDualRel_iff (F := P) (d := modalSimType .dia)
                (fun z w => rDia z (w 0)) y (Function.update u 0 z)).trans (by simp)
          rw [heq]; exact hDia y
    | .imp => (isSmooth_iff (F := P) (d := modalSimType .imp)
        (fun y u => tImp y (u 0) (u 1))).mpr <| fun k x u => by
          have hk : k = 0 ∨ k = 1 := by
            rcases k with ⟨k, _⟩; match k with | 0 => exact .inl rfl | 1 => exact .inr rfl
          rcases hk with rfl | rfl
          · have heq : relDualSection (F := P) (d := modalSimType .imp)
                (fun y w => tImp y (w 0) (w 1)) 0 x u =
                {z | ∀ y, tImp y z (u 1) → P.upv x y} := Set.ext fun z =>
              (mem_relDualSection_iff _ 0 x u z).trans <|
                (galoisDualRel_iff (F := P) (d := modalSimType .imp)
                  (fun y w => tImp y (w 0) (w 1)) x (Function.update u 0 z)).trans <| by
                  have hne : (1 : Fin 2) ≠ 0 := by decide
                  simp only [Function.update_self, Function.update_of_ne hne]; exact Iff.rfl
            rw [heq]; exact hImp₁ x (u 1)
          · have heq : relDualSection (F := P) (d := modalSimType .imp)
                (fun y w => tImp y (w 0) (w 1)) 1 x u =
                {v | ∀ y, tImp y (u 0) v → P.upv x y} := Set.ext fun v =>
              (mem_relDualSection_iff _ 1 x u v).trans <|
                (galoisDualRel_iff (F := P) (d := modalSimType .imp)
                  (fun y w => tImp y (w 0) (w 1)) x (Function.update u 1 v)).trans <| by
                  have hne : (0 : Fin 2) ≠ 1 := by decide
                  simp only [Function.update_self, Function.update_of_ne hne]; exact Iff.rfl
            rw [heq]; exact isExtent_swap_iff_isIntent.mpr (hImp₂ x (u 0))

@[simp] theorem ofRels_RBox (P : PolarityFrame.{u}) (hSep : P.IsSeparated)
    (rBox rDia tImp hBox hDia hImp₁ hImp₂) :
    (ofRels P hSep rBox rDia tImp hBox hDia hImp₁ hImp₂).RBox = rBox := by
  funext y v; exact propext Iff.rfl
@[simp] theorem ofRels_RDia (P : PolarityFrame.{u}) (hSep : P.IsSeparated)
    (rBox rDia tImp hBox hDia hImp₁ hImp₂) :
    (ofRels P hSep rBox rDia tImp hBox hDia hImp₁ hImp₂).RDia = rDia := by
  funext z x; exact propext Iff.rfl
@[simp] theorem ofRels_TImp (P : PolarityFrame.{u}) (hSep : P.IsSeparated)
    (rBox rDia tImp hBox hDia hImp₁ hImp₂) :
    (ofRels P hSep rBox rDia tImp hBox hDia hImp₁ hImp₂).TImp = tImp := by
  funext y x v; exact propext Iff.rfl

/-! ### Full complex implicative modal lattice and concrete operators -/

section ComplexAlgebra
variable (F : ModalFrame.{u})

/-- The full complex implicative modal lattice on the stable sets of a modal frame `F`. -/
@[expose, instance_reducible] def toImplicativeModalLattice :
    ImplicativeModalLattice (StableSet F.toPolarityFrame) :=
  @NormalLatticeExpansion.toImplicativeModalLattice (StableSet F.toPolarityFrame) _ _
    F.fullComplexAlgebra

/-- Converting `F.toImplicativeModalLattice` back to a normal lattice expansion recovers
`F.fullComplexAlgebra`. -/
theorem toImplicativeModalLattice_toNLE :
    @ImplicativeModalLattice.toNLE (StableSet F.toPolarityFrame) _ _
      F.toImplicativeModalLattice = F.fullComplexAlgebra := by
  have hop : (@ImplicativeModalLattice.toNLE (StableSet F.toPolarityFrame) _ _
      F.toImplicativeModalLattice).op = F.fullComplexAlgebra.op := by
    funext j v; cases j
    · change singleSortedOp (F.rel .dia) (fun _ => v 0) = singleSortedOp (F.rel .dia) v
      congr 1; exact (fun_fin1_eq v).symm
    · change singleSortedOp (F.rel .box) (fun _ => v 0) = singleSortedOp (F.rel .box) v
      congr 1; exact (fun_fin1_eq v).symm
    · change singleSortedOp (F.rel .imp) (fun i => if i = 0 then v 0 else v 1) =
        singleSortedOp (F.rel .imp) v
      congr 1; funext ⟨k, _⟩; match k with | 0 => rfl | 1 => rfl
  cases h1 : @ImplicativeModalLattice.toNLE (StableSet F.toPolarityFrame) _ _
    F.toImplicativeModalLattice
  cases h2 : F.fullComplexAlgebra; rw [h1, h2] at hop; cases hop; rfl

/-- Complex implication operation `⇒` on stable sets. -/
def impOp (A C : StableSet F.toPolarityFrame) : StableSet F.toPolarityFrame :=
  F.toImplicativeModalLattice.imp A C
theorem impOp_def : F.impOp = F.toImplicativeModalLattice.imp := by funext A C; simp only [impOp]
theorem impOp_apply (A C : StableSet F.toPolarityFrame) :
    F.impOp A C = F.toImplicativeModalLattice.imp A C := by simp only [impOp]
theorem impOp_eq_singleSortedOp (A C : StableSet F.toPolarityFrame) :
    F.impOp A C = singleSortedOp (F.rel .imp) (fun i => if i = 0 then A else C) := by
  simp only [impOp]; rfl

/-- Complex box operation `⊞` on stable sets. -/
def boxOp (A : StableSet F.toPolarityFrame) : StableSet F.toPolarityFrame :=
  F.toImplicativeModalLattice.box A
theorem boxOp_def : F.boxOp = F.toImplicativeModalLattice.box := by funext A; simp only [boxOp]
theorem boxOp_apply (A : StableSet F.toPolarityFrame) :
    F.boxOp A = F.toImplicativeModalLattice.box A := by simp only [boxOp]
theorem boxOp_eq_singleSortedOp (A : StableSet F.toPolarityFrame) :
    F.boxOp A = singleSortedOp (F.rel .box) (fun _ => A) := by simp only [boxOp]; rfl

/-- Complex diamond operation `⟐` on stable sets. -/
def diaOp (A : StableSet F.toPolarityFrame) : StableSet F.toPolarityFrame :=
  F.toImplicativeModalLattice.dia A
theorem diaOp_def : F.diaOp = F.toImplicativeModalLattice.dia := by funext A; simp only [diaOp]
theorem diaOp_apply (A : StableSet F.toPolarityFrame) :
    F.diaOp A = F.toImplicativeModalLattice.dia A := by simp only [diaOp]
theorem diaOp_eq_singleSortedOp (A : StableSet F.toPolarityFrame) :
    F.diaOp A = singleSortedOp (F.rel .dia) (fun _ => A) := by simp only [diaOp]; rfl

/-- Powerset image operator `⊳` generated by `T^{∂1∂}`. -/
def arrowImgOp (U : Set F.Z₁) (V : Set F.ZDual) : Set F.ZDual :=
  {y | ∃ x ∈ U, ∃ v ∈ V, F.TImp y x v}
theorem arrowImgOp_def : F.arrowImgOp = fun U V => {y | ∃ x ∈ U, ∃ v ∈ V, F.TImp y x v} := by
  funext U V; simp only [arrowImgOp]
@[simp] theorem mem_arrowImgOp_iff (U : Set F.Z₁) (V : Set F.ZDual) (y : F.ZDual) :
    y ∈ F.arrowImgOp U V ↔ ∃ x ∈ U, ∃ v ∈ V, F.TImp y x v := Iff.rfl
/-- Sorted Galois operator `▸ : 𝒢(Z₁) × 𝒢(Z∂) → 𝒢(Z∂)` closing `arrowImgOp`. -/
def arrowGaloisOp (A : StableSet F.toPolarityFrame) (B : CostableSet F.toPolarityFrame) :
    CostableSet F.toPolarityFrame :=
  Concept.ofObjects (Function.swap F.upv) (F.arrowImgOp A.extent B.extent)
theorem arrowGaloisOp_def : F.arrowGaloisOp = fun A B =>
    Concept.ofObjects (Function.swap F.upv) (F.arrowImgOp A.extent B.extent) := by
  funext A B; simp only [arrowGaloisOp]
theorem arrowGaloisOp_apply (A : StableSet F.toPolarityFrame)
    (B : CostableSet F.toPolarityFrame) :
    F.arrowGaloisOp A B =
      Concept.ofObjects (Function.swap F.upv) (F.arrowImgOp A.extent B.extent) := by
  simp only [arrowGaloisOp]
/-- Powerset residual `⇓` of `⊳` in its second argument: `U ⇓ Y = ⋃ {W | U ⊳ W ⊆ Y}`. -/
def downArrowPow (U : Set F.Z₁) (Y : Set F.ZDual) : Set F.ZDual :=
  ⋃ (W : Set F.ZDual) (_ : F.arrowImgOp U W ⊆ Y), W
theorem downArrowPow_def :
    F.downArrowPow = fun U Y => ⋃ (W : Set F.ZDual) (_ : F.arrowImgOp U W ⊆ Y), W := by
  funext U Y; simp only [downArrowPow]
/-- Powerset product operator `⊙` generated by `R^{111}`. -/
def odotOp (U V : Set F.Z₁) : Set F.Z₁ := {x | ∃ u ∈ U, ∃ z ∈ V, F.R111 x u z}
theorem odotOp_def : F.odotOp = fun U V => {x | ∃ u ∈ U, ∃ z ∈ V, F.R111 x u z} := by
  funext U V; simp only [odotOp]
@[simp] theorem mem_odotOp_iff (U V : Set F.Z₁) (x : F.Z₁) :
    x ∈ F.odotOp U V ↔ ∃ u ∈ U, ∃ z ∈ V, F.R111 x u z := Iff.rfl
/-- Powerset residual `⇒_T` of `⊙`. -/
def impPowOp (U W : Set F.Z₁) : Set F.Z₁ := {x | ∀ u ∈ U, ∀ z, F.R111 z u x → z ∈ W}
theorem impPowOp_def : F.impPowOp = fun U W => {x | ∀ u ∈ U, ∀ z, F.R111 z u x → z ∈ W} := by
  funext U W; simp only [impPowOp]
@[simp] theorem mem_impPowOp_iff (U W : Set F.Z₁) (x : F.Z₁) :
    x ∈ F.impPowOp U W ↔ ∀ u ∈ U, ∀ z, F.R111 z u x → z ∈ W := Iff.rfl
/-- Closure `⊘` of the restriction of `⊙` to Galois stable sets. -/
def overtOp (A H : StableSet F.toPolarityFrame) : StableSet F.toPolarityFrame :=
  Concept.ofObjects F.upv (F.odotOp A.extent H.extent)
theorem overtOp_def :
    F.overtOp = fun A H => Concept.ofObjects F.upv (F.odotOp A.extent H.extent) := by
  funext A H; simp only [overtOp]
theorem overtOp_apply (A H : StableSet F.toPolarityFrame) :
    F.overtOp A H = Concept.ofObjects F.upv (F.odotOp A.extent H.extent) := by simp only [overtOp]
/-- Powerset diamond image operator `◇_□` generated by `R_□`. -/
def boxImgOp (V : Set F.ZDual) : Set F.ZDual := {v | ∃ y ∈ V, F.RBox v y}
theorem boxImgOp_def : F.boxImgOp = fun V => {v | ∃ y ∈ V, F.RBox v y} := by
  funext V; simp only [boxImgOp]
@[simp] theorem mem_boxImgOp_iff (V : Set F.ZDual) (v : F.ZDual) :
    v ∈ F.boxImgOp V ↔ ∃ y ∈ V, F.RBox v y := Iff.rfl
/-- Powerset dual image operator `□_R` generated by `R''_□`. -/
def boxPowOp (U : Set F.Z₁) : Set F.Z₁ := {x | ∀ z, F.RBoxDoublePrime x z → z ∈ U}
theorem boxPowOp_def : F.boxPowOp = fun U => {x | ∀ z, F.RBoxDoublePrime x z → z ∈ U} := by
  funext U; simp only [boxPowOp]
@[simp] theorem mem_boxPowOp_iff (U : Set F.Z₁) (x : F.Z₁) :
    x ∈ F.boxPowOp U ↔ ∀ z, F.RBoxDoublePrime x z → z ∈ U := Iff.rfl
/-- Powerset image operator `◇_◇` generated by `R_◇`. -/
def diaImgOp (U : Set F.Z₁) : Set F.Z₁ := {z | ∃ x ∈ U, F.RDia z x}
theorem diaImgOp_def : F.diaImgOp = fun U => {z | ∃ x ∈ U, F.RDia z x} := by
  funext U; simp only [diaImgOp]
@[simp] theorem mem_diaImgOp_iff (U : Set F.Z₁) (z : F.Z₁) :
    z ∈ F.diaImgOp U ↔ ∃ x ∈ U, F.RDia z x := Iff.rfl
/-- Dual box operator on co-stable sets: `■ B = (◇_◇ B')'`. -/
def dualBoxOp (B : CostableSet F.toPolarityFrame) : CostableSet F.toPolarityFrame :=
  (Concept.ofObjects F.upv (F.diaImgOp B.intent)).swap
theorem dualBoxOp_def :
    F.dualBoxOp = fun B => (Concept.ofObjects F.upv (F.diaImgOp B.intent)).swap := by
  funext B; simp only [dualBoxOp]
theorem dualBoxOp_apply (B : CostableSet F.toPolarityFrame) :
    F.dualBoxOp B = (Concept.ofObjects F.upv (F.diaImgOp B.intent)).swap := by
  simp only [dualBoxOp]
/-- Powerset dual image operator on `Z∂` generated by `R''_◇`. -/
def dualBoxPowOp (V : Set F.ZDual) : Set F.ZDual := {y | ∀ v, F.RDiaDoublePrime y v → v ∈ V}
theorem dualBoxPowOp_def :
    F.dualBoxPowOp = fun V => {y | ∀ v, F.RDiaDoublePrime y v → v ∈ V} := by
  funext V; simp only [dualBoxPowOp]
@[simp] theorem mem_dualBoxPowOp_iff (V : Set F.ZDual) (y : F.ZDual) :
    y ∈ F.dualBoxPowOp V ↔ ∀ v, F.RDiaDoublePrime y v → v ∈ V := Iff.rfl

/-! ### Implication characterizations, residuation, and Remark `residual of tright` -/

private theorem imageOp_imp_eq_arrowImgOp (A C : StableSet F.toPolarityFrame) :
    imageOp (F.rel .imp) (fun k =>
      (F.toPolarityFrame.toSortConcept ((modalSimType .imp).input k)
        (if k = 0 then A else C)).extent) = F.arrowImgOp A.extent C.intent := by
  ext y; rw [mem_imageOp_iff, mem_arrowImgOp_iff]; constructor
  · rintro ⟨u, hR, hu⟩; have h1 := hu 1; have hne : (1 : Fin 2) ≠ 0 := by decide
    exact ⟨u 0, by simpa [PolarityFrame.toSortConcept_one] using hu 0, u 1,
      by simpa [hne, PolarityFrame.toSortConcept_dual, Concept.extent_swap] using h1,
      by rw [TImp_iff, ← impArgs_eq_tuple u]; exact hR⟩
  · rintro ⟨x, hx, v, hv, hT⟩
    refine ⟨impArgs F.toPolarityFrame x v, hT, fun ⟨k, _⟩ => ?_⟩
    match k with
    | 0 => change x ∈ (F.toPolarityFrame.toSortConcept .one A).extent
           simpa [PolarityFrame.toSortConcept_one] using hx
    | 1 => change v ∈ (F.toPolarityFrame.toSortConcept .dual C).extent
           simpa [PolarityFrame.toSortConcept_dual, Concept.extent_swap] using hv

/-- `impOp A C` equals the swap of `arrowGaloisOp A C.swap` (i.e. `(A ▸ C')'`). -/
theorem impOp_eq_arrowGaloisOp_swap (A C : StableSet F.toPolarityFrame) :
    F.impOp A C = (F.arrowGaloisOp A C.swap).swap := by
  rw [impOp_eq_singleSortedOp, singleSortedOp_apply, arrowGaloisOp_apply]
  refine (F.toPolarityFrame.ofSortConcept_dual _).trans ?_
  congr 1; apply Concept.ext'
  rw [intent_galoisOp, Concept.intent_ofObjects, imageOp_imp_eq_arrowImgOp, Concept.extent_swap]
  rfl

/-- Extent of `impOp A C` equals the lower polar `⊥(A ⊳ C')`. -/
theorem extent_impOp_eq_lowerPolar_arrowImgOp (A C : StableSet F.toPolarityFrame) :
    (F.impOp A C).extent = lowerPolar F.upv (F.arrowImgOp A.extent C.intent) := by
  rw [impOp_eq_arrowGaloisOp_swap, arrowGaloisOp_apply, Concept.extent_swap,
    Concept.intent_ofObjects, Concept.extent_swap, upperPolar_swap]

/-- Item 4 of eq `Ra prop`: pointwise `T'` characterization of `A ⇒ C`. -/
theorem mem_impOp_iff_TPrime (A C : StableSet F.toPolarityFrame) (u : F.Z₁) :
    u ∈ (F.impOp A C).extent ↔ ∀ x ∈ A.extent, ∀ y ∈ C.intent, F.TPrime u x y := by
  rw [extent_impOp_eq_lowerPolar_arrowImgOp, mem_lowerPolar_iff]
  simp only [mem_arrowImgOp_iff, TPrime_iff]
  exact ⟨fun h x hx y hy w hT => h ⟨x, hx, y, hy, hT⟩,
    fun h w ⟨x, hx, y, hy, hT⟩ => h x hx y hy w hT⟩

/-- Item 3 of eq `Ra prop`: `u ∈ (Γ x ⇒ {y}') ↔ u T' x y`. -/
theorem mem_impOp_gamma_open_iff (u x : F.Z₁) (y : F.ZDual) :
    u ∈ (F.impOp (F.gamma₁ x) (F.open₁ y)).extent ↔ F.TPrime u x y := by
  rw [mem_impOp_iff_TPrime]
  refine ⟨fun h => h x (F.mem_self_gamma₁ x) y
      ((F.mem_intent_open₁_iff y y).mpr (F.leDual_refl y)), fun h x' hx' y' hy' => ?_⟩
  rw [PolarityFrame.mem_gamma₁_iff] at hx'; rw [PolarityFrame.mem_intent_open₁_iff] at hy'
  exact F.TPrime_mono_third hy' (F.TPrime_mono_second hx' h)

/-- Item 1 of eq `Ra prop`: `(⋁ᵢ Aᵢ) ⇒ (⋂ⱼ Cⱼ) = ⋂ᵢ ⋂ⱼ (Aᵢ ⇒ Cⱼ)`. -/
theorem impOp_iSup_iInf {ι κ : Sort*} (A : ι → StableSet F.toPolarityFrame)
    (C : κ → StableSet F.toPolarityFrame) :
    F.impOp (⨆ i, A i) (⨅ j, C j) = ⨅ i, ⨅ j, F.impOp (A i) (C j) := by
  have hcomp := singleSortedOp_isCompleteNormalOp (F.smooth .imp)
  have hu0 : ∀ (X Y X' : StableSet F.toPolarityFrame),
      Function.update (fun k : Fin 2 => if k = 0 then X else Y) 0 X' =
        fun k => if k = 0 then X' else Y := fun _ _ _ => by
    funext ⟨k, _⟩; match k with | 0 => simp | 1 => simp
  have hu1 : ∀ (X Y Y' : StableSet F.toPolarityFrame),
      Function.update (fun k : Fin 2 => if k = 0 then X else Y) 1 Y' =
        fun k => if k = 0 then X else Y' := fun _ _ _ => by
    funext ⟨k, _⟩; match k with | 0 => simp | 1 => simp
  have h1 : F.impOp (⨆ i, A i) (⨅ j, C j) = ⨅ i, F.impOp (A i) (⨅ j, C j) := by
    have h := hcomp.map_iJoin 0 (fun k => if k = 0 then ⨆ i, A i else ⨅ j, C j) A
    change singleSortedOp (F.rel .imp) (Function.update _ 0 (⨆ i, A i)) =
      ⨅ i, singleSortedOp (F.rel .imp) (Function.update _ 0 (A i)) at h
    simp only [hu0, ← impOp_eq_singleSortedOp] at h; exact h
  rw [h1]; congr 1; funext i
  have h := hcomp.map_iJoin 1 (fun k => if k = 0 then A i else ⨅ j, C j) C
  change singleSortedOp (F.rel .imp) (Function.update _ 1 (⨅ j, C j)) =
    ⨅ j, singleSortedOp (F.rel .imp) (Function.update _ 1 (C j)) at h
  simp only [hu1, ← impOp_eq_singleSortedOp] at h; exact h

/-- Item 2 of eq `Ra prop`: `A ⇒ C = ⋂_{x ∈ A} ⋂_{y ∈ C'} (Γ x ⇒ {y}')`. -/
theorem impOp_eq_biInf_gamma_open (A C : StableSet F.toPolarityFrame) :
    F.impOp A C = ⨅ x ∈ A.extent, ⨅ y ∈ C.intent, F.impOp (F.gamma₁ x) (F.open₁ y) := by
  apply Concept.ext; ext u; rw [mem_impOp_iff_TPrime]
  simp only [Concept.extent_iInf, Set.mem_iInter, mem_impOp_gamma_open_iff]

/-- Residuation of the powerset operators `⊙` and `⇒_T`: `V ⊆ U ⇒_T W ↔ U ⊙ V ⊆ W`. -/
theorem subset_impPowOp_iff (U V W : Set F.Z₁) : V ⊆ F.impPowOp U W ↔ F.odotOp U V ⊆ W :=
  ⟨fun h _ ⟨u, hu, _, hx, hR⟩ => h hx u hu _ hR, fun h _ hx u hu _ hR => h ⟨u, hu, _, hx, hR⟩⟩

/-- Proposition `ra_long_and_short` (first part): `A ⊘ H ≤ C ↔ H ≤ A ⇒ C`. -/
theorem overtOp_le_iff_le_impOp (A H C : StableSet F.toPolarityFrame) :
    F.overtOp A H ≤ C ↔ H ≤ F.impOp A C := by
  rw [overtOp_apply, Concept.ofObjects_le_iff, ← Concept.extent_subset_extent_iff]
  constructor
  · intro h x hx; rw [mem_impOp_iff_TPrime]; intro u hu y hy
    have hsub : {z | F.R111 z u x} ⊆ C.extent := fun z hz => h ⟨u, hu, x, hx, hz⟩
    have hup : C.intent ⊆ upperPolar F.upv {z | F.R111 z u x} :=
      C.upperPolar_extent ▸ upperPolar_anti F.upv hsub
    have hy' : y ∈ upperPolar F.upv (lowerPolar F.upv {v | F.RPerm v u x}) := by
      have heq : {z | F.R111 z u x} = lowerPolar F.upv {v | F.RPerm v u x} :=
        Set.ext fun _ => by simp only [Set.mem_ofPred_eq, R111_iff, mem_lowerPolar_iff]
      rw [← heq]; exact hup hy
    have hInt : Order.IsIntent F.upv {v | F.RPerm v u x} := F.isIntent_TPrime_third x u
    rw [Order.isIntent_iff.mp hInt] at hy'; exact hy'
  · rintro h z ⟨u, hu, x, hx, hR⟩
    rw [← C.lowerPolar_intent, mem_lowerPolar_iff]; intro y hy
    exact hR y ((F.mem_impOp_iff_TPrime A C x).mp (h hx) u hu y hy)

/-- Proposition `ra_long_and_short` (second part): `(A ⇒ C).extent = A.extent ⇒_T C.extent`. -/
theorem extent_impOp_eq_impPowOp (A C : StableSet F.toPolarityFrame) :
    (F.impOp A C).extent = F.impPowOp A.extent C.extent := by
  ext x; constructor
  · intro hx u hu z hR
    have hsub : F.odotOp A.extent (F.gamma₁ x).extent ⊆ C.extent :=
      Concept.ofObjects_le_iff.mp
        ((F.overtOp_le_iff_le_impOp A (F.gamma₁ x) C).mpr ((F.gamma₁_le_iff x _).mpr hx))
    exact hsub ⟨u, hu, x, F.mem_self_gamma₁ x, hR⟩
  · intro hx
    rw [← F.gamma₁_le_iff, ← F.overtOp_le_iff_le_impOp, overtOp_apply, Concept.ofObjects_le_iff]
    rintro z ⟨u, hu, x', hx', hR⟩; rw [PolarityFrame.mem_gamma₁_iff] at hx'
    exact hx u hu z (F.R111_anti_second_third (F.le₁_refl u) hx' hR)

/-- Equivalent `R^{111}` characterization of `A ⇒ C` (eq `Ra equivalent characterizations`). -/
theorem mem_impOp_iff_R111 (A C : StableSet F.toPolarityFrame) (x : F.Z₁) :
    x ∈ (F.impOp A C).extent ↔ ∀ u ∈ A.extent, ∀ z, F.R111 z u x → z ∈ C.extent := by
  rw [extent_impOp_eq_impPowOp, mem_impPowOp_iff]

/-- Residuation of `⊳` and `⇓` on powersets: `V ⊆ U ⇓ Y ↔ U ⊳ V ⊆ Y`. -/
theorem subset_downArrowPow_iff (U : Set F.Z₁) (V Y : Set F.ZDual) :
    V ⊆ F.downArrowPow U Y ↔ F.arrowImgOp U V ⊆ Y := by
  constructor
  · rintro h y ⟨x, hx, v, hv, hT⟩; have hv' := h hv
    rw [downArrowPow_def, Set.mem_iUnion₂] at hv'
    rcases hv' with ⟨W, hW, hvW⟩; exact hW ⟨x, hx, v, hvW, hT⟩
  · intro h v hv; rw [downArrowPow_def]; exact Set.mem_iUnion₂.mpr ⟨V, h, hv⟩

/-- Pointwise membership in `U ⇓ Y`: `v ∈ U ⇓ Y ↔ U ⊳ {v} ⊆ Y`. -/
theorem mem_downArrowPow_iff (U : Set F.Z₁) (Y : Set F.ZDual) (v : F.ZDual) :
    v ∈ F.downArrowPow U Y ↔ F.arrowImgOp U {v} ⊆ Y := by
  rw [← Set.singleton_subset_iff, subset_downArrowPow_iff]

/-- Remark `residual of tright`: `(A ⊘ H).extent = ⊥(A ⇓ H')`. -/
theorem overtOp_eq_downArrow_polar (A H : StableSet F.toPolarityFrame) :
    (F.overtOp A H).extent = lowerPolar F.upv (F.downArrowPow A.extent H.intent) := by
  let D : StableSet F.toPolarityFrame :=
    Concept.ofIsExtent F.upv (lowerPolar F.upv (F.downArrowPow A.extent H.intent))
      Order.isExtent_lowerPolar
  have hAdj : ∀ C : StableSet F.toPolarityFrame, D ≤ C ↔ H ≤ F.impOp A C := by
    intro C
    have h1 : H ≤ F.impOp A C ↔ F.arrowImgOp A.extent C.intent ⊆ H.intent := by
      rw [← Concept.extent_subset_extent_iff, extent_impOp_eq_lowerPolar_arrowImgOp,
        ← subset_upperPolar_iff_subset_lowerPolar, H.upperPolar_extent]
    rw [h1, ← F.subset_downArrowPow_iff A.extent C.intent H.intent]; constructor
    · intro hle
      have hsub : lowerPolar F.upv (F.downArrowPow A.extent H.intent) ⊆ C.extent :=
        Concept.extent_subset_extent_iff.mpr hle
      have hup := upperPolar_anti F.upv hsub; rw [C.upperPolar_extent] at hup
      have hInt : Order.IsIntent F.upv (F.downArrowPow A.extent H.intent) := by
        have hEq : F.downArrowPow A.extent H.intent = powersetResidual (F.rel .imp) 1
            (fun k => (F.toPolarityFrame.toSortConcept ((modalSimType .imp).input k)
              (if k = 0 then A else H)).extent) H.intent := by
          ext v; rw [mem_downArrowPow_iff, mem_powersetResidual_iff]
          have himg : imageOp (F.rel .imp) (Function.update (fun k =>
              (F.toPolarityFrame.toSortConcept ((modalSimType .imp).input k)
                (if k = 0 then A else H)).extent) 1 {v}) = F.arrowImgOp A.extent {v} := by
            ext y; rw [mem_imageOp_iff, mem_arrowImgOp_iff]; constructor
            · rintro ⟨u, hR, hu⟩; have h0 := hu 0; have hne : (0 : Fin 2) ≠ 1 := by decide
              refine ⟨u 0, ?_, u 1, by simpa using hu 1,
                by rw [TImp_iff, ← impArgs_eq_tuple u]; exact hR⟩
              simpa [Function.update, hne, PolarityFrame.toSortConcept_one] using h0
            · rintro ⟨x, hx, w, hw, hT⟩
              refine ⟨impArgs F.toPolarityFrame x w, hT, fun ⟨k, hk⟩ => ?_⟩
              match k with
              | 0 =>
                have hne : (⟨0, hk⟩ : Fin 2) ≠ 1 := by simp [Fin.ext_iff]
                change x ∈ Function.update (fun k => (F.toPolarityFrame.toSortConcept
                  ((modalSimType .imp).input k) (if k = 0 then A else H)).extent) 1 {v} ⟨0, hk⟩
                rw [Function.update_of_ne hne]
                change x ∈ (F.toPolarityFrame.toSortConcept .one A).extent
                simpa [PolarityFrame.toSortConcept_one] using hx
              | 1 =>
                change w ∈ Function.update (fun k => (F.toPolarityFrame.toSortConcept
                  ((modalSimType .imp).input k) (if k = 0 then A else H)).extent) 1 {v} 1
                rw [Function.update_self]; exact hw
          rw [himg]
        rw [hEq]; exact isExtent_swap_iff_isIntent.mp <|
          isExtent_powersetResidual (F.rel .imp) (F.smooth .imp) 1 _
            (isExtent_swap_iff_isIntent.mpr H.isIntent_intent)
      rw [Order.isIntent_iff.mp hInt] at hup; exact hup
    · intro hsub; rw [← Concept.extent_subset_extent_iff]
      change lowerPolar F.upv (F.downArrowPow A.extent H.intent) ⊆ C.extent
      rw [← C.lowerPolar_intent]; exact lowerPolar_anti F.upv hsub
  have heq : F.overtOp A H = D := le_antisymm
    ((F.overtOp_le_iff_le_impOp A H D).mpr ((hAdj D).mp le_rfl))
    ((hAdj (F.overtOp A H)).mpr ((F.overtOp_le_iff_le_impOp A H _).mp le_rfl))
  rw [heq]; rfl

/-! ### Necessity characterizations (Proposition `box_as_restriction` & monotonicity) -/

private theorem imageOp_box_eq_boxImgOp (A : StableSet F.toPolarityFrame) :
    imageOp (F.rel .box) (fun k =>
      (F.toPolarityFrame.toSortConcept ((modalSimType .box).input k) A).extent) =
      F.boxImgOp A.intent := by
  ext y; rw [mem_imageOp_iff, mem_boxImgOp_iff]; constructor
  · rintro ⟨u, hR, hu⟩
    exact ⟨u 0, by simpa [PolarityFrame.toSortConcept_dual, Concept.extent_swap] using hu 0,
      by rw [RBox_iff, ← fun_fin1_eq u]; exact hR⟩
  · rintro ⟨v, hv, hR⟩; refine ⟨fun _ => v, hR, fun _ => ?_⟩
    change v ∈ (F.toPolarityFrame.toSortConcept .dual A).extent
    simpa [PolarityFrame.toSortConcept_dual, Concept.extent_swap] using hv

/-- Extent of `boxOp A` equals `⊥(◇_□ A')`. -/
theorem extent_boxOp_eq_lowerPolar_boxImgOp (A : StableSet F.toPolarityFrame) :
    (F.boxOp A).extent = lowerPolar F.upv (F.boxImgOp A.intent) := by
  rw [boxOp_eq_singleSortedOp, singleSortedOp_apply]
  have hswap : F.toPolarityFrame.ofSortConcept (modalSimType .box).output
      (galoisOp (F.rel .box) (fun k =>
        F.toPolarityFrame.toSortConcept ((modalSimType .box).input k) A)) =
      (galoisOp (F.rel .box) (fun k =>
        F.toPolarityFrame.toSortConcept ((modalSimType .box).input k) A)).swap :=
    F.toPolarityFrame.ofSortConcept_dual _
  rw [hswap, Concept.extent_swap, intent_galoisOp, imageOp_box_eq_boxImgOp]
  exact upperPolar_swap (r := F.upv) (F.boxImgOp A.intent)

/-- Proposition `box_as_restriction`: `(boxOp A).extent = boxPowOp A.extent`. -/
theorem extent_boxOp_eq_boxPowOp (A : StableSet F.toPolarityFrame) :
    (F.boxOp A).extent = F.boxPowOp A.extent := by
  ext x; rw [extent_boxOp_eq_lowerPolar_boxImgOp, mem_lowerPolar_iff, mem_boxPowOp_iff]
  have h1 : (∀ ⦃y⦄, y ∈ F.boxImgOp A.intent → F.upv x y) ↔
      A.intent ⊆ {v | F.RBoxPrime x v} := by
    simp only [mem_boxImgOp_iff, Set.subset_def, Set.mem_ofPred_eq, RBoxPrime_iff]
    exact ⟨fun h v hv y hR => h ⟨v, hv, hR⟩, fun h y ⟨v, hv, hR⟩ => h v hv y hR⟩
  have h3 : A.intent ⊆ {v | F.RBoxPrime x v} ↔
      lowerPolar F.upv {v | F.RBoxPrime x v} ⊆ A.extent :=
    ⟨fun h => A.lowerPolar_intent ▸ lowerPolar_anti F.upv h, fun h => by
      have hup := upperPolar_anti F.upv h
      rw [A.upperPolar_extent, Order.isIntent_iff.mp (F.isIntent_RBoxPrime_right x)] at hup
      exact hup⟩
  have h4 : lowerPolar F.upv {v | F.RBoxPrime x v} = {z | F.RBoxDoublePrime x z} :=
    Set.ext fun _ => by simp only [mem_lowerPolar_iff, Set.mem_ofPred_eq, RBoxDoublePrime_iff]
  rw [h1, h3, h4]; rfl

/-- Pointwise satisfaction clause for necessity: `x ∈ (boxOp A).extent ↔ ∀ z, x R''_□ z → z ∈ A`.
-/
theorem mem_boxOp_iff (A : StableSet F.toPolarityFrame) (x : F.Z₁) :
    x ∈ (F.boxOp A).extent ↔ ∀ z, F.RBoxDoublePrime x z → z ∈ A.extent := by
  rw [extent_boxOp_eq_boxPowOp, mem_boxPowOp_iff]

/-- Complete multiplicativity of `boxOp`: `⊞ (⋂ᵢ Aᵢ) = ⋂ᵢ ⊞ Aᵢ`. -/
theorem boxOp_iInf {ι : Sort*} (A : ι → StableSet F.toPolarityFrame) :
    F.boxOp (⨅ i, A i) = ⨅ i, F.boxOp (A i) := by
  apply Concept.ext; ext x; simp only [mem_boxOp_iff, Concept.extent_iInf, Set.mem_iInter]
  exact ⟨fun h i z hz => h z hz i, fun h z hz i => h i z hz⟩

/-- Lemma `monotonicity_props_of_R_double_prime` (left): `R''_□` is antitone on the left. -/
theorem rBoxDoublePrime_anti_left {u z p : F.Z₁}
    (huz : F.le₁ u z) (hzp : F.RBoxDoublePrime z p) : F.RBoxDoublePrime u p :=
  fun y huy => hzp y (fun w hw => (F.le₁_iff u z).mp huz w (huy w hw))
/-- Lemma `monotonicity_props_of_R_double_prime` (right): `R''_□` is monotone on the right. -/
theorem rBoxDoublePrime_mono_right {z p q : F.Z₁}
    (hzp : F.RBoxDoublePrime z p) (hpq : F.le₁ p q) : F.RBoxDoublePrime z q :=
  fun y hzy => (F.le₁_iff p q).mp hpq y (hzp y hzy)

/-! ### Possibility and dual box characterizations (Proposition `dual_box_as_restriction`) -/

private theorem imageOp_dia_eq_diaImgOp (A : StableSet F.toPolarityFrame) :
    imageOp (F.rel .dia) (fun k =>
      (F.toPolarityFrame.toSortConcept ((modalSimType .dia).input k) A).extent) =
      F.diaImgOp A.extent := by
  ext z; rw [mem_imageOp_iff, mem_diaImgOp_iff]; constructor
  · rintro ⟨u, hR, hu⟩
    exact ⟨u 0, by simpa [PolarityFrame.toSortConcept_one] using hu 0,
      by rw [RDia_iff, ← fun_fin1_eq u]; exact hR⟩
  · rintro ⟨x, hx, hR⟩; refine ⟨fun _ => x, hR, fun _ => ?_⟩
    change x ∈ (F.toPolarityFrame.toSortConcept .one A).extent
    simpa [PolarityFrame.toSortConcept_one] using hx

/-- `diaOp A` is the Galois closure of `diaImgOp A.extent`. -/
theorem diaOp_eq_ofObjects_diaImgOp (A : StableSet F.toPolarityFrame) :
    F.diaOp A = Concept.ofObjects F.upv (F.diaImgOp A.extent) := by
  rw [diaOp_eq_singleSortedOp, singleSortedOp_apply]
  refine (F.toPolarityFrame.ofSortConcept_one _).trans ?_
  apply Concept.ext'; rw [intent_galoisOp, Concept.intent_ofObjects, imageOp_dia_eq_diaImgOp]; rfl

/-- Swap of `diaOp A` equals `dualBoxOp A.swap`. -/
theorem dualBoxOp_swap_eq_diaOp_swap (A : StableSet F.toPolarityFrame) :
    (F.diaOp A).swap = F.dualBoxOp A.swap := by
  rw [diaOp_eq_ofObjects_diaImgOp, dualBoxOp_apply, Concept.intent_swap]

/-- Order duality between `dualBoxOp` on co-stable sets and `diaOp` on stable sets. -/
theorem dualBoxOp_le_iff_swap_le_diaOp (B C : CostableSet F.toPolarityFrame) :
    F.dualBoxOp B ≤ C ↔ C.swap ≤ F.diaOp B.swap := by
  have h : (F.dualBoxOp B).swap = F.diaOp B.swap := by
    rw [← Concept.swap_swap B, ← dualBoxOp_swap_eq_diaOp_swap, Concept.swap_swap,
      Concept.swap_swap]
  rw [← Concept.swap_le_swap_iff, h]

/-- Proposition `dual_box_as_restriction`: `(dualBoxOp B).extent = dualBoxPowOp B.extent`. -/
theorem extent_dualBoxOp_eq_dualBoxPowOp (B : CostableSet F.toPolarityFrame) :
    (F.dualBoxOp B).extent = F.dualBoxPowOp B.extent := by
  ext y; rw [dualBoxOp_apply, Concept.extent_swap, Concept.intent_ofObjects, mem_upperPolar_iff,
    mem_dualBoxPowOp_iff]
  have h1 : (∀ ⦃z⦄, z ∈ F.diaImgOp B.intent → F.upv z y) ↔
      B.intent ⊆ {x | F.RDiaPrime y x} := by
    simp only [mem_diaImgOp_iff, Set.subset_def, Set.mem_ofPred_eq, RDiaPrime_iff]
    exact ⟨fun h x hx z hR => h ⟨x, hx, hR⟩, fun h z ⟨x, hx, hR⟩ => h x hx z hR⟩
  have h3 : B.intent ⊆ {x | F.RDiaPrime y x} ↔
      upperPolar F.upv {x | F.RDiaPrime y x} ⊆ B.extent := by
    constructor
    · intro hsub
      have hB : B.extent = upperPolar F.upv B.intent := by
        rw [← lowerPolar_swap]; exact B.lowerPolar_intent.symm
      rw [hB]; exact upperPolar_anti F.upv hsub
    · intro hsub; have hlow := lowerPolar_anti F.upv hsub
      have hB : lowerPolar F.upv B.extent = B.intent := by
        rw [← upperPolar_swap]; exact B.upperPolar_extent
      rw [hB, Order.isExtent_iff.mp (F.isExtent_RDiaPrime_right y)] at hlow; exact hlow
  have h4 : upperPolar F.upv {x | F.RDiaPrime y x} = {v | F.RDiaDoublePrime y v} :=
    Set.ext fun _ => by simp only [mem_upperPolar_iff, Set.mem_ofPred_eq, RDiaDoublePrime_iff]
  rw [h1, h3, h4]; rfl

/-- Co-satisfaction clause for possibility:
`y ∈ (diaOp A).intent ↔ ∀ v, y R''_◇ v → v ∈ A.intent`. -/
theorem mem_intent_diaOp_iff (A : StableSet F.toPolarityFrame) (y : F.ZDual) :
    y ∈ (F.diaOp A).intent ↔ ∀ v, F.RDiaDoublePrime y v → v ∈ A.intent := by
  have h := Set.ext_iff.mp (F.extent_dualBoxOp_eq_dualBoxPowOp A.swap) y
  rw [← dualBoxOp_swap_eq_diaOp_swap, Concept.extent_swap, mem_dualBoxPowOp_iff,
    Concept.extent_swap] at h; exact h

/-- Complete additivity of `diaOp`: `⟐ (⋁ᵢ Aᵢ) = ⋁ᵢ ⟐ Aᵢ`. -/
theorem diaOp_iSup {ι : Sort*} (A : ι → StableSet F.toPolarityFrame) :
    F.diaOp (⨆ i, A i) = ⨆ i, F.diaOp (A i) := by
  apply Concept.ext'; ext y; simp only [mem_intent_diaOp_iff, Concept.intent_iSup, Set.mem_iInter]
  exact ⟨fun h i v hv => h v hv i, fun h v hv i => h i v hv⟩

/-- `R''_◇` is antitone on the left with respect to `leDual`. -/
theorem rDiaDoublePrime_anti_left {y₁ y₂ v : F.ZDual}
    (hy : F.leDual y₁ y₂) (h : F.RDiaDoublePrime y₂ v) : F.RDiaDoublePrime y₁ v :=
  fun z hz => h z (fun w hw => (F.leDual_iff y₁ y₂).mp hy w (hz w hw))
/-- `R''_◇` is monotone on the right with respect to `leDual`. -/
theorem rDiaDoublePrime_mono_right {y v₁ v₂ : F.ZDual}
    (h : F.RDiaDoublePrime y v₁) (hv : F.leDual v₁ v₂) : F.RDiaDoublePrime y v₂ :=
  fun z hz => (F.leDual_iff v₁ v₂).mp hv z (h z hz)

end ComplexAlgebra

end ModalFrame

/-! ### Relational models, satisfaction/co-satisfaction clauses, and soundness -/

/-- A relational model `(𝔉, V)` on a modal frame `𝔉` assigns a Galois stable set `V(pₙ)` to each
propositional variable `pₙ`. -/
structure ModalModel (F : ModalFrame.{u}) where
  /-- Valuation of propositional variables as Galois stable sets. -/
  val : ℕ → StableSet F.toPolarityFrame

namespace ModalModel
variable {F : ModalFrame.{u}} (M : ModalModel F)

/-- Interpretation `⟦φ⟧ ∈ 𝒢(Z₁)` of a modal formula in `M` via the full complex algebra `𝔉⁺`. -/
def interp (φ : ModalFormula) : StableSet F.toPolarityFrame :=
  @Formula.eval _ _ _ _ _ F.fullComplexAlgebra M.val φ
theorem interp_def : M.interp = @Formula.eval _ _ _ _ _ F.fullComplexAlgebra M.val := by
  funext φ; simp only [interp]
theorem interp_apply (φ : ModalFormula) :
    M.interp φ = @Formula.eval _ _ _ _ _ F.fullComplexAlgebra M.val φ := by simp only [interp]
/-- Satisfaction relation `x ⊩ φ` defined by `x ∈ ⟦φ⟧`. -/
def satisfies (x : F.Z₁) (φ : ModalFormula) : Prop := x ∈ (M.interp φ).extent
theorem satisfies_def : M.satisfies = fun x φ => x ∈ (M.interp φ).extent := by
  funext x φ; exact propext Iff.rfl
theorem satisfies_iff (x : F.Z₁) (φ : ModalFormula) :
    M.satisfies x φ ↔ x ∈ (M.interp φ).extent := Iff.rfl
/-- Co-satisfaction (refutation) relation `y ⊩ᵈ φ` defined by `y ∈ ⟦φ⟧'`. -/
def cosatisfies (y : F.ZDual) (φ : ModalFormula) : Prop := y ∈ (M.interp φ).intent
theorem cosatisfies_def : M.cosatisfies = fun y φ => y ∈ (M.interp φ).intent := by
  funext y φ; exact propext Iff.rfl
theorem cosatisfies_iff (y : F.ZDual) (φ : ModalFormula) :
    M.cosatisfies y φ ↔ y ∈ (M.interp φ).intent := Iff.rfl

@[simp] theorem interp_var (n : ℕ) : M.interp (.var n) = M.val n := by
  let _ := F.fullComplexAlgebra; simp [interp_apply]
@[simp] theorem interp_top : M.interp .top = ⊤ := by
  let _ := F.fullComplexAlgebra; simp [interp_apply]
@[simp] theorem interp_bot : M.interp .bot = ⊥ := by
  let _ := F.fullComplexAlgebra; simp [interp_apply]
@[simp] theorem interp_and (φ ψ : ModalFormula) :
    M.interp (.and φ ψ) = M.interp φ ⊓ M.interp ψ := by
  let _ := F.fullComplexAlgebra; simp [interp_apply]
@[simp] theorem interp_or (φ ψ : ModalFormula) :
    M.interp (.or φ ψ) = M.interp φ ⊔ M.interp ψ := by
  let _ := F.fullComplexAlgebra; simp [interp_apply]
@[simp] theorem interp_box (φ : ModalFormula) :
    M.interp (ModalFormula.box φ) = F.boxOp (M.interp φ) := by
  let _ := F.toImplicativeModalLattice
  rw [interp_apply, interp_apply, ← F.toImplicativeModalLattice_toNLE, ModalFormula.eval_box]; rfl
@[simp] theorem interp_dia (φ : ModalFormula) :
    M.interp (ModalFormula.dia φ) = F.diaOp (M.interp φ) := by
  let _ := F.toImplicativeModalLattice
  rw [interp_apply, interp_apply, ← F.toImplicativeModalLattice_toNLE, ModalFormula.eval_dia]; rfl
@[simp] theorem interp_imp (φ ψ : ModalFormula) :
    M.interp (ModalFormula.imp φ ψ) = F.impOp (M.interp φ) (M.interp ψ) := by
  let _ := F.toImplicativeModalLattice
  rw [interp_apply, interp_apply, interp_apply, ← F.toImplicativeModalLattice_toNLE,
    ModalFormula.eval_imp]; rfl

/-- Table `sat` clause 1: `x ⊩ pₙ ↔ x ∈ V(pₙ)`. -/
@[simp] theorem satisfies_var (x : F.Z₁) (n : ℕ) :
    M.satisfies x (.var n) ↔ x ∈ (M.val n).extent := by simp [satisfies_iff]
/-- Table `sat` clause 2: `x ⊩ ⊤ ↔ True`. -/
@[simp] theorem satisfies_top (x : F.Z₁) : M.satisfies x .top ↔ True := by simp [satisfies_iff]
/-- Table `sat` clause 3: `y ⊩ᵈ ⊥ ↔ True`. -/
@[simp] theorem cosatisfies_bot (y : F.ZDual) : M.cosatisfies y .bot ↔ True := by
  simp [cosatisfies_iff]
/-- Table `sat` clause 4: `x ⊩ φ ∧ ψ ↔ x ⊩ φ ∧ x ⊩ ψ`. -/
@[simp] theorem satisfies_and (x : F.Z₁) (φ ψ : ModalFormula) :
    M.satisfies x (.and φ ψ) ↔ M.satisfies x φ ∧ M.satisfies x ψ := by simp [satisfies_iff]
/-- Table `sat` clause 5: `y ⊩ᵈ φ ∨ ψ ↔ y ⊩ᵈ φ ∧ y ⊩ᵈ ψ`. -/
@[simp] theorem cosatisfies_or (y : F.ZDual) (φ ψ : ModalFormula) :
    M.cosatisfies y (.or φ ψ) ↔ M.cosatisfies y φ ∧ M.cosatisfies y ψ := by simp [cosatisfies_iff]
/-- Table `sat` clause 6: `y ⊩ᵈ ◇φ ↔ ∀ v, y R''_◇ v → v ⊩ᵈ φ`. -/
theorem cosatisfies_dia (y : F.ZDual) (φ : ModalFormula) :
    M.cosatisfies y (ModalFormula.dia φ) ↔
      ∀ v : F.ZDual, F.RDiaDoublePrime y v → M.cosatisfies v φ := by
  simp only [cosatisfies_iff, interp_dia, ModalFrame.mem_intent_diaOp_iff]
/-- Table `sat` clause 7: `x ⊩ □φ ↔ ∀ z, x R''_□ z → z ⊩ φ`. -/
theorem satisfies_box (x : F.Z₁) (φ : ModalFormula) :
    M.satisfies x (ModalFormula.box φ) ↔
      ∀ z : F.Z₁, F.RBoxDoublePrime x z → M.satisfies z φ := by
  simp only [satisfies_iff, interp_box, ModalFrame.mem_boxOp_iff]
/-- Table `sat` clause 8a (`T'` clause): `x ⊩ φ → ψ ↔ ∀ u y, u ⊩ φ ∧ y ⊩ᵈ ψ → x T' u y`. -/
theorem satisfies_imp_TPrime (x : F.Z₁) (φ ψ : ModalFormula) :
    M.satisfies x (ModalFormula.imp φ ψ) ↔
      ∀ (u : F.Z₁) (y : F.ZDual), M.satisfies u φ ∧ M.cosatisfies y ψ → F.TPrime x u y := by
  simp only [satisfies_iff, cosatisfies_iff, interp_imp, ModalFrame.mem_impOp_iff_TPrime]
  exact ⟨fun h u y ⟨hu, hy⟩ => h u hu y hy, fun h u hu y hy => h u y ⟨hu, hy⟩⟩
/-- Table `sat` clause 8b (`R^{111}` clause):
`x ⊩ φ → ψ ↔ ∀ u z, u ⊩ φ ∧ z R^{111} u x → z ⊩ ψ`. -/
theorem satisfies_imp_R111 (x : F.Z₁) (φ ψ : ModalFormula) :
    M.satisfies x (ModalFormula.imp φ ψ) ↔
      ∀ u z : F.Z₁, M.satisfies u φ ∧ F.R111 z u x → M.satisfies z ψ := by
  simp only [satisfies_iff, interp_imp, ModalFrame.mem_impOp_iff_R111]
  exact ⟨fun h u z ⟨hu, hR⟩ => h u hu z hR, fun h u hu z hR => h u z ⟨hu, hR⟩⟩
/-- Equivalence of the two satisfaction clauses for implication in Table `sat`. -/
theorem satisfies_imp_TPrime_iff_R111 (x : F.Z₁) (φ ψ : ModalFormula) :
    (∀ (u : F.Z₁) (y : F.ZDual), M.satisfies u φ ∧ M.cosatisfies y ψ → F.TPrime x u y) ↔
      (∀ u z : F.Z₁, M.satisfies u φ ∧ F.R111 z u x → M.satisfies z ψ) :=
  (M.satisfies_imp_TPrime x φ ψ).symm.trans (M.satisfies_imp_R111 x φ ψ)
end ModalModel

/-! ### Relational validity and soundness of minimal single-operator and fusion logics -/

/-- Validity of a modal sequent `φ ⊢ ψ` in a relational model `M`. -/
def ValidSequentInModalModel {F : ModalFrame.{u}} (M : ModalModel F)
    (φ ψ : ModalFormula) : Prop :=
  ∀ x : F.Z₁, M.satisfies x φ → M.satisfies x ψ
theorem validSequentInModalModel_def {F : ModalFrame.{u}} (M : ModalModel F) :
    ValidSequentInModalModel M = fun φ ψ => ∀ x : F.Z₁, M.satisfies x φ → M.satisfies x ψ := by
  funext φ ψ; exact propext Iff.rfl
theorem validSequentInModalModel_iff {F : ModalFrame.{u}} (M : ModalModel F)
    (φ ψ : ModalFormula) :
    ValidSequentInModalModel M φ ψ ↔ ∀ x : F.Z₁, M.satisfies x φ → M.satisfies x ψ := Iff.rfl
theorem validSequentInModalModel_iff_le {F : ModalFrame.{u}} (M : ModalModel F)
    (φ ψ : ModalFormula) : ValidSequentInModalModel M φ ψ ↔ M.interp φ ≤ M.interp ψ :=
  Concept.extent_subset_extent_iff.symm
/-- Validity of a modal sequent `φ ⊢ ψ` in a modal frame `F` (across all valuations on `F`). -/
def ValidSequentInModalFrame (F : ModalFrame.{u}) (φ ψ : ModalFormula) : Prop :=
  ∀ M : ModalModel F, ValidSequentInModalModel M φ ψ
theorem validSequentInModalFrame_def (F : ModalFrame.{u}) :
    ValidSequentInModalFrame F =
      fun φ ψ => ∀ M : ModalModel F, ValidSequentInModalModel M φ ψ := by
  funext φ ψ; exact propext Iff.rfl
@[simp] theorem validSequentInModalFrame_iff (F : ModalFrame.{u}) (φ ψ : ModalFormula) :
    ValidSequentInModalFrame F φ ψ ↔ ∀ M : ModalModel F, ValidSequentInModalModel M φ ψ := Iff.rfl
/-- Frame validity coincides with algebraic validity in the full complex algebra `𝔉⁺`. -/
theorem validSequentInModalFrame_iff_validSequentInAlg (F : ModalFrame.{u}) (φ ψ : ModalFormula) :
    ValidSequentInModalFrame F φ ψ ↔
      @ValidSequentInAlg _ _ (StableSet F.toPolarityFrame) _ _ F.fullComplexAlgebra φ ψ := by
  let _ := F.fullComplexAlgebra; rw [validSequentInModalFrame_iff, validSequentInAlg_iff]
  exact ⟨fun h v => (validSequentInModalModel_iff_le ⟨v⟩ φ ψ).mp (h ⟨v⟩),
    fun h M => (validSequentInModalModel_iff_le M φ ψ).mpr (h M.val)⟩

/-! ### Single-operator subsystems `Λ^→`, `Λ_□`, `Λ_◇` and soundness propositions -/

/-- Single-operator similarity type for implication `→ : (1, ∂; ∂)`. -/
abbrev impSimType : SimilarityType Unit := fun _ => modalSimType .imp
/-- Single-operator similarity type for necessity `□ : (∂; ∂)`. -/
abbrev boxSimType : SimilarityType Unit := fun _ => modalSimType .box
/-- Single-operator similarity type for possibility `◇ : (1; 1)`. -/
abbrev diaSimType : SimilarityType Unit := fun _ => modalSimType .dia

/-- Embed a single-operator formula for operator `j : ModalOp` into `ModalFormula`. -/
def singleOpFormulaToModal (j : ModalOp) : Formula (fun _ : Unit => modalSimType j) → ModalFormula
  | .var n => .var n | .top => .top | .bot => .bot
  | .and φ ψ => .and (singleOpFormulaToModal j φ) (singleOpFormulaToModal j ψ)
  | .or φ ψ => .or (singleOpFormulaToModal j φ) (singleOpFormulaToModal j ψ)
  | .op () args => .op j (fun k => singleOpFormulaToModal j (args k))
@[simp] theorem singleOpFormulaToModal_var (j : ModalOp) (n : ℕ) :
    singleOpFormulaToModal j (.var n) = .var n := by simp only [singleOpFormulaToModal]
@[simp] theorem singleOpFormulaToModal_top (j : ModalOp) :
    singleOpFormulaToModal j .top = .top := by simp only [singleOpFormulaToModal]
@[simp] theorem singleOpFormulaToModal_bot (j : ModalOp) :
    singleOpFormulaToModal j .bot = .bot := by simp only [singleOpFormulaToModal]
@[simp] theorem singleOpFormulaToModal_and (j : ModalOp)
    (φ ψ : Formula (fun _ : Unit => modalSimType j)) :
    singleOpFormulaToModal j (.and φ ψ) =
      .and (singleOpFormulaToModal j φ) (singleOpFormulaToModal j ψ) := by
  simp only [singleOpFormulaToModal]
@[simp] theorem singleOpFormulaToModal_or (j : ModalOp)
    (φ ψ : Formula (fun _ : Unit => modalSimType j)) :
    singleOpFormulaToModal j (.or φ ψ) =
      .or (singleOpFormulaToModal j φ) (singleOpFormulaToModal j ψ) := by
  simp only [singleOpFormulaToModal]
@[simp] theorem singleOpFormulaToModal_op (j : ModalOp)
    (args : Fin (modalSimType j).arity → Formula (fun _ : Unit => modalSimType j)) :
    singleOpFormulaToModal j (.op () args) =
      .op j (fun k => singleOpFormulaToModal j (args k)) := by
  simp only [singleOpFormulaToModal]
/-- Embed a single-operator implication formula into `ModalFormula`. -/
abbrev impFormulaToModal : Formula impSimType → ModalFormula := singleOpFormulaToModal .imp
/-- Embed a single-operator box formula into `ModalFormula`. -/
abbrev boxFormulaToModal : Formula boxSimType → ModalFormula := singleOpFormulaToModal .box
/-- Embed a single-operator diamond formula into `ModalFormula`. -/
abbrev diaFormulaToModal : Formula diaSimType → ModalFormula := singleOpFormulaToModal .dia
/-- Project a `ModalFrame` to its single-operator reduct for `j : ModalOp`. -/
abbrev ModalFrame.toSingleOpFrame (F : ModalFrame.{u}) (j : ModalOp) :
    SortedFrame.{u, 0} (fun _ : Unit => modalSimType j) :=
  ⟨F.toPolarityFrame, F.separated, fun _ => F.rel j, fun _ => F.smooth j⟩
/-- Project a `ModalFrame` to its implication reduct `SortedFrame impSimType`. -/
abbrev ModalFrame.toImpFrame (F : ModalFrame.{u}) : SortedFrame.{u, 0} impSimType :=
  F.toSingleOpFrame .imp
/-- Project a `ModalFrame` to its box reduct `SortedFrame boxSimType`. -/
abbrev ModalFrame.toBoxFrame (F : ModalFrame.{u}) : SortedFrame.{u, 0} boxSimType :=
  F.toSingleOpFrame .box
/-- Project a `ModalFrame` to its diamond reduct `SortedFrame diaSimType`. -/
abbrev ModalFrame.toDiaFrame (F : ModalFrame.{u}) : SortedFrame.{u, 0} diaSimType :=
  F.toSingleOpFrame .dia

private theorem eval_singleOpFormulaToModal (F : ModalFrame.{u}) (j : ModalOp)
    (v : ℕ → StableSet F.toPolarityFrame) (φ : Formula (fun _ : Unit => modalSimType j)) :
    @Formula.eval _ _ _ _ _ F.fullComplexAlgebra v (singleOpFormulaToModal j φ) =
      @Formula.eval _ _ _ _ _ (F.toSingleOpFrame j).fullComplexAlgebra v φ := by
  let _ := F.fullComplexAlgebra; let _ := (F.toSingleOpFrame j).fullComplexAlgebra
  induction φ with
  | var _ | top | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | op u args ih =>
    cases u
    simp only [singleOpFormulaToModal_op, Formula.eval_op, SortedFrame.fullComplexAlgebra_op]
    congr 1; funext k; exact ih k

private theorem soundness_singleOp_modal (F : ModalFrame.{u}) (j : ModalOp)
    {φ ψ : Formula (fun _ : Unit => modalSimType j)}
    (h : Derives (fun _ : Unit => modalSimType j) ∅ φ ψ) :
    ValidSequentInModalFrame F (singleOpFormulaToModal j φ) (singleOpFormulaToModal j ψ) := by
  let _ := F.fullComplexAlgebra
  rw [validSequentInModalFrame_iff_validSequentInAlg, validSequentInAlg_iff]; intro v
  rw [eval_singleOpFormulaToModal, eval_singleOpFormulaToModal]
  exact (@validSequentInAlg_iff _ _ _ _ _ (F.toSingleOpFrame j).fullComplexAlgebra _ _).mp
    (@minimal_soundness _ _ φ ψ h (StableSet F.toPolarityFrame) _ _
      (F.toSingleOpFrame j).fullComplexAlgebra) v

/-- Proposition `soundness_for_implication`: the single-operator minimal implication logic `Λ^→`
is sound in every `SortedFrame impSimType`. -/
theorem soundness_for_implication (F : SortedFrame.{u, 0} impSimType)
    {φ ψ : Formula impSimType} (h : Derives impSimType ∅ φ ψ) :
    @ValidSequentInAlg _ _ (StableSet F.toPolarityFrame) _ _ F.fullComplexAlgebra φ ψ :=
  @minimal_soundness _ impSimType φ ψ h (StableSet F.toPolarityFrame) _ _ F.fullComplexAlgebra
/-- Soundness of the single-operator minimal implication logic `Λ^→` in every `ModalFrame`. -/
theorem soundness_for_implication_modal (F : ModalFrame.{u})
    {φ ψ : Formula impSimType} (h : Derives impSimType ∅ φ ψ) :
    ValidSequentInModalFrame F (impFormulaToModal φ) (impFormulaToModal ψ) :=
  soundness_singleOp_modal F .imp h
/-- Proposition `soundness_for_box`: the single-operator minimal necessity logic `Λ_□` is sound
in every `SortedFrame boxSimType`. -/
theorem soundness_for_box (F : SortedFrame.{u, 0} boxSimType)
    {φ ψ : Formula boxSimType} (h : Derives boxSimType ∅ φ ψ) :
    @ValidSequentInAlg _ _ (StableSet F.toPolarityFrame) _ _ F.fullComplexAlgebra φ ψ :=
  @minimal_soundness _ boxSimType φ ψ h (StableSet F.toPolarityFrame) _ _ F.fullComplexAlgebra
/-- Soundness of the single-operator minimal necessity logic `Λ_□` in every `ModalFrame`. -/
theorem soundness_for_box_modal (F : ModalFrame.{u})
    {φ ψ : Formula boxSimType} (h : Derives boxSimType ∅ φ ψ) :
    ValidSequentInModalFrame F (boxFormulaToModal φ) (boxFormulaToModal ψ) :=
  soundness_singleOp_modal F .box h
/-- Proposition `soundness_for_diamond`: the single-operator minimal possibility logic `Λ_◇` is
sound in every `SortedFrame diaSimType`. -/
theorem soundness_for_diamond (F : SortedFrame.{u, 0} diaSimType)
    {φ ψ : Formula diaSimType} (h : Derives diaSimType ∅ φ ψ) :
    @ValidSequentInAlg _ _ (StableSet F.toPolarityFrame) _ _ F.fullComplexAlgebra φ ψ :=
  @minimal_soundness _ diaSimType φ ψ h (StableSet F.toPolarityFrame) _ _ F.fullComplexAlgebra
/-- Soundness of the single-operator minimal possibility logic `Λ_◇` in every `ModalFrame`. -/
theorem soundness_for_diamond_modal (F : ModalFrame.{u})
    {φ ψ : Formula diaSimType} (h : Derives diaSimType ∅ φ ψ) :
    ValidSequentInModalFrame F (diaFormulaToModal φ) (diaFormulaToModal ψ) :=
  soundness_singleOp_modal F .dia h
/-- Soundness of the minimal fusion logic `Λ^→_{□◇}` in every modal frame `F`. -/
theorem soundness_fusion_modal (F : ModalFrame.{u})
    {φ ψ : ModalFormula} (h : Derives modalSimType ∅ φ ψ) :
    ValidSequentInModalFrame F φ ψ := by
  rw [validSequentInModalFrame_iff_validSequentInAlg]
  exact @minimal_soundness _ modalSimType φ ψ h (StableSet F.toPolarityFrame) _ _
    F.fullComplexAlgebra
/-- Soundness of any axiomatic extension `Λ^→_{□◇} + Γ` in every modal frame `F` validating
`Γ`. -/
theorem soundness_modal_ext (F : ModalFrame.{u}) {Γ : Set (ModalFormula × ModalFormula)}
    (hΓ : ∀ s ∈ Γ, ValidSequentInModalFrame F s.1 s.2)
    {φ ψ : ModalFormula} (h : Derives modalSimType Γ φ ψ) :
    ValidSequentInModalFrame F φ ψ := by
  rw [validSequentInModalFrame_iff_validSequentInAlg]
  exact @soundness_derives _ modalSimType Γ (StableSet F.toPolarityFrame) _ _ F.fullComplexAlgebra
    (fun s hs => (validSequentInModalFrame_iff_validSequentInAlg F s.1 s.2).mp (hΓ s hs)) φ ψ h

end Papers.arxiv_2412_15736
