module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milo Moses, Jacek Horecki, Konrad Deka, Jan
   Tulowiecki, "Clifford circuits over non-cyclic abelian groups", arXiv:2402.13994,
   https://arxiv.org/abs/2402.13994. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2402_13994.Defs
public import Papers.arxiv_2402_13994.LocalClifford

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_13994.AbelianStructure
import Papers.arxiv_2402_13994.AutDecomposition
import Papers.arxiv_2402_13994.Gates
import Papers.arxiv_2402_13994.GeneratingSet
import Papers.arxiv_2402_13994.SymplecticAction

/-!
# Repaired Multi-Qudit Clifford Decomposition (Theorem `main-theorem-2`)

This module proves the repaired Theorem `main-theorem-2` (`main.tex:376-381`) of Milo Moses,
Jacek Horecki, Konrad Deka, and Jan Tułowiecki, *Clifford circuits over non-cyclic abelian groups*
(`arXiv:2402.13994`): for every finite abelian group $G$ and every $n \\in \\mathbb{N}$, every
Clifford operator $U \\in \\mathrm{Cliff}(G^n)$ decomposes (up to global phase) into at most
$108 (\\lfloor \\log_2 |G| \\rfloor + 1)^2 (n + 1)^3$ one-qudit Clifford gates and two-qudit
automorphism gates.

## Main results

- `clifford_multi_qudit_decomposition`: explicit polynomial decomposition of every
  $U \\in \\mathrm{Cliff}(G^n)$ into one-qudit Clifford gates and two-qudit automorphism gates.

## References

- Milo Moses, Jacek Horecki, Konrad Deka, and Jan Tułowiecki,
  *Clifford circuits over non-cyclic abelian groups*, `arXiv:2402.13994`, Section 3.
-/

public section

namespace Papers.arxiv_2402_13994

open Cslib.Quantum

/-! ### Repaired Theorem `main-theorem-2`: polynomial multi-qudit decomposition -/

private theorem autGate_one {G : Type*} [CommGroup G] [Fintype G] :
    autGate (1 : G ≃* G) = 1 := by
  classical
  apply unitaryOp_ext_ket; intro x
  simp [autGate_ket]

private theorem autGate_mul {G : Type*} [CommGroup G] [Fintype G] (α β : G ≃* G) :
    autGate (α * β) = autGate α * autGate β := by
  classical
  apply unitaryOp_ext_ket; intro x
  simp [autGate_ket]

/-- Coordinatewise inclusion $G \hookrightarrow G^n$ on coordinate $j$. -/
private def piSingleHom {G : Type*} [CommGroup G] {n : ℕ} (j : Fin n) : G →* (Fin n → G) where
  toFun g := Function.update 1 j g
  map_one' := by ext r; by_cases h : r = j <;> simp [h]
  map_mul' a b := by ext r; by_cases h : r = j <;> simp [h]

private theorem piSingleHom_apply {G : Type*} [CommGroup G] {n : ℕ} (j : Fin n) (g : G)
    (r : Fin n) : piSingleHom j g r = if r = j then g else 1 := by
  by_cases h : r = j <;> simp [piSingleHom, h]

/-- Convert a `LocalAutStep G n` into a `OneOrTwoQuditGate G n` (1-for-1). -/
private noncomputable def localAutStepToGate {G : Type*} [CommGroup G] [Fintype G] {n : ℕ} :
    LocalAutStep G n → OneOrTwoQuditGate G n
  | .oneQudit j α => .oneQudit j (autGate α) (autGate_mem_cliffordGroup α)
  | .twoQudit j k hjk β => .twoQuditAut j k hjk β

private theorem evalOneOrTwoGate_localAutStep {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (s : LocalAutStep G n) :
    evalOneOrTwoGate (localAutStepToGate s) = autGate (evalLocalAutStep s) := by
  cases s with
  | oneQudit j α => rw [localAutStepToGate, evalOneOrTwoGate_oneQudit, oneQuditUnitary_autGate]
  | twoQudit j k hjk β => rw [localAutStepToGate, evalOneOrTwoGate_twoQuditAut]

private theorem evalOneOrTwoCircuit_localAutList {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (L : List (LocalAutStep G n)) :
    evalOneOrTwoCircuit (L.map localAutStepToGate) = autGate (evalLocalAutList L) := by
  induction L with
  | nil => simp [autGate_one]
  | cons s rest ih =>
    rw [List.map_cons, evalOneOrTwoCircuit_cons, evalOneOrTwoGate_localAutStep, ih,
      evalLocalAutList_cons, ← autGate_mul]

/-- Coordinatewise dual isomorphism $\widehat{G^n} \xrightarrow{\sim} G^n$ induced by a single
dual isomorphism $i_0 : \widehat{G} \xrightarrow{\sim} G$. -/
private def piDualIso {G : Type*} [CommGroup G] {n : ℕ} (i₀ : Char G ≃* G) :
    Char (Fin n → G) ≃* (Fin n → G) where
  toFun χ j := i₀ (χ.comp (piSingleHom j))
  invFun x :=
    { toFun := fun y ↦ ∏ j : Fin n, i₀.symm (x j) (y j)
      map_one' := by simp
      map_mul' := fun y₁ y₂ ↦ by simp [map_mul, Finset.prod_mul_distrib] }
  left_inv χ := by
    apply MonoidHom.ext; intro y
    have hy : y = ∏ j : Fin n, piSingleHom j (y j) := by
      ext r
      rw [Finset.prod_apply, Finset.prod_eq_single r]
      · simp [piSingleHom_apply]
      · intro j _ hjr; simp [piSingleHom_apply, Ne.symm hjr]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    conv_rhs => rw [hy]
    rw [map_prod χ]
    change ∏ j : Fin n, i₀.symm (i₀ (χ.comp (piSingleHom j))) (y j) =
      ∏ j : Fin n, χ (piSingleHom j (y j))
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [MulEquiv.symm_apply_apply]
  right_inv x := by
    ext j
    have hcomp : ({ toFun := fun y : Fin n → G ↦ ∏ r : Fin n, i₀.symm (x r) (y r)
                    map_one' := by simp
                    map_mul' := fun y₁ y₂ ↦ by simp [map_mul, Finset.prod_mul_distrib] } :
        Char (Fin n → G)).comp (piSingleHom j) = i₀.symm (x j) := by
      apply MonoidHom.ext; intro g
      simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Finset.prod_eq_single j]
      · simp [piSingleHom_apply]
      · intro r _ hrj; simp [piSingleHom_apply, hrj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    change i₀ _ = x j
    rw [hcomp, MulEquiv.apply_symm_apply]
  map_mul' χ₁ χ₂ := by
    ext j
    have hcomp : (χ₁ * χ₂).comp (piSingleHom j) =
        χ₁.comp (piSingleHom j) * χ₂.comp (piSingleHom j) := by
      apply MonoidHom.ext; intro g; simp
    change i₀ _ = i₀ _ * i₀ _
    rw [hcomp, map_mul]

/-- The product of one-qudit Fourier gates on all wires equals `fourierGate (piDualIso i₀)`. -/
private theorem fourierGate_piDualIso {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (i₀ : Char G ≃* G) :
    evalOneOrTwoCircuit ((List.finRange n).map (fun j : Fin n ↦
        OneOrTwoQuditGate.oneQudit j (fourierGate i₀) (fourierGate_mem_cliffordGroup i₀))) =
      fourierGate (piDualIso i₀) := by
  classical
  have hgen : ∀ (L : List (Fin n)) (hnd : L.Nodup) (x : Fin n → G),
      ((evalOneOrTwoCircuit (L.map (fun j : Fin n ↦
          OneOrTwoQuditGate.oneQudit j (fourierGate i₀) (fourierGate_mem_cliffordGroup i₀))) :
          UnitaryOp (Fin n → G)) :
        EuclideanSpace ℂ (Fin n → G) →L[ℂ] EuclideanSpace ℂ (Fin n → G)) (ket x) =
        (((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ ^ L.length) •
          ∑ y : Fin n → G, (if ∀ j ∉ L, y j = x j then
            ∏ j ∈ L.toFinset, star ((i₀.symm (y j) (x j) : ℂ)) else 0) • ket y := by
    intro L
    induction L with
    | nil =>
      intro _ x
      simp only [List.map_nil, evalOneOrTwoCircuit_nil, unitaryOp_one_apply, List.length_nil,
        pow_zero, one_smul, List.toFinset_nil, Finset.prod_empty, List.not_mem_nil]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        have hne : ¬ (∀ j : Fin n, y j = x j) := fun h ↦ hy (funext h)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    | cons a rest ih =>
      intro hnd x
      have ha_not : a ∉ rest := (List.nodup_cons.mp hnd).1
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      rw [List.map_cons, evalOneOrTwoCircuit_cons, unitaryOp_mul_apply, ih hnd_rest x, map_smul]
      ext z
      have hlhs_coord :
          ((((evalOneOrTwoGate (OneOrTwoQuditGate.oneQudit a (fourierGate i₀)
              (fourierGate_mem_cliffordGroup i₀)) : UnitaryOp (Fin n → G)) :
            EuclideanSpace ℂ (Fin n → G) →L[ℂ] EuclideanSpace ℂ (Fin n → G))
            (∑ y : Fin n → G, (if ∀ j ∉ rest, y j = x j then
              ∏ j ∈ rest.toFinset, star (i₀.symm (y j) (x j) : ℂ) else 0) • ket y)).ofLp z) =
          (((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ *
            if ∀ j ∉ a :: rest, z j = x j then
              ∏ j ∈ (a :: rest).toFinset, star (i₀.symm (z j) (x j) : ℂ) else 0) := by
        rw [evalOneOrTwoGate_oneQudit, map_sum]
        have hterm : ∀ y : Fin n → G,
            (((oneQuditUnitary a (fourierGate i₀) : UnitaryOp (Fin n → G)) :
              EuclideanSpace ℂ (Fin n → G) →L[ℂ] EuclideanSpace ℂ (Fin n → G))
              ((if ∀ j ∉ rest, y j = x j then
                ∏ j ∈ rest.toFinset, star (i₀.symm (y j) (x j) : ℂ) else 0) • ket y)).ofLp z =
            (if ∀ j ∉ rest, y j = x j then
              ∏ j ∈ rest.toFinset, star (i₀.symm (y j) (x j) : ℂ) else 0) *
              (if Function.update y a (z a) = z then
                ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ * star (i₀.symm (z a) (y a) : ℂ)
              else 0) := by
          intro y
          rw [map_smul, PiLp.smul_apply, smul_eq_mul]
          congr 1
          rw [oneQuditUnitary_ket]
          have hsum_ofLp : (∑ g : G,
              (((fourierGate i₀ : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
                (ket (y a))).ofLp g) • ket (Function.update y a g)).ofLp z =
              ∑ g : G, (((fourierGate i₀ : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
                (ket (y a))).ofLp g) * (ket (Function.update y a g)).ofLp z := by simp
          rw [hsum_ofLp]
          by_cases hupd : Function.update y a (z a) = z
          · rw [Finset.sum_eq_single (z a)]
            · simp only [hupd, ket_apply, ↓reduceIte, mul_one, fourierGate_ket]
              have hfs : ((((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ •
                  ∑ χ : Char G, star (χ (y a) : ℂ) • ket (i₀ χ)).ofLp (z a)) =
                  ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ *
                    ∑ χ : Char G, star (χ (y a) : ℂ) * (ket (i₀ χ)).ofLp (z a) := by simp
              rw [hfs, Finset.sum_eq_single (i₀.symm (z a))]
              · simp [ket_apply]
              · intro χ _ hχ
                have hne : z a ≠ i₀ χ := fun h ↦ hχ (by rw [h, MulEquiv.symm_apply_apply])
                simp [ket_apply, hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro g _ hg
              have hne : z ≠ Function.update y a g :=
                fun h ↦ hg (by simpa using (congrFun h a).symm)
              simp [ket_apply, hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp only [hupd, ↓reduceIte]
            refine Finset.sum_eq_zero fun g _ ↦ ?_
            have hne : z ≠ Function.update y a g := by
              intro h; apply hupd
              have hga : g = z a := by simpa using (congrFun h a).symm
              rw [← hga, h]
            simp [ket_apply, hne]
        have hsum_z : (∑ y : Fin n → G, ((oneQuditUnitary a (fourierGate i₀) :
            UnitaryOp (Fin n → G)) : EuclideanSpace ℂ (Fin n → G) →L[ℂ]
              EuclideanSpace ℂ (Fin n → G))
            ((if ∀ j ∉ rest, y j = x j then
              ∏ j ∈ rest.toFinset, star (i₀.symm (y j) (x j) : ℂ) else 0) • ket y)).ofLp z =
            ∑ y : Fin n → G, (((oneQuditUnitary a (fourierGate i₀) :
              UnitaryOp (Fin n → G)) : EuclideanSpace ℂ (Fin n → G) →L[ℂ]
                EuclideanSpace ℂ (Fin n → G))
              ((if ∀ j ∉ rest, y j = x j then
                ∏ j ∈ rest.toFinset, star (i₀.symm (y j) (x j) : ℂ) else 0) • ket y)).ofLp z := by
          simp
        rw [hsum_z]
        simp_rw [hterm]
        by_cases hcond : ∀ j ∉ a :: rest, z j = x j
        · rw [Finset.sum_eq_single (Function.update z a (x a))]
          · have hrest_ok : ∀ j ∉ rest, Function.update z a (x a) j = x j := by
              intro j hj
              by_cases hja : j = a
              · subst hja; simp
              · simp [hja, hcond j (by simp [hja, hj])]
            have hupd_eq : Function.update (Function.update z a (x a)) a (z a) = z := by
              ext r; by_cases hr : r = a <;> simp [hr]
            simp only [iff_true_intro hrest_ok, hupd_eq, iff_true_intro hcond, ↓reduceIte,
              Function.update_self, List.toFinset_cons]
            rw [Finset.prod_insert (by simpa using ha_not)]
            have hprod_eq : ∏ j ∈ rest.toFinset,
                star (i₀.symm (Function.update z a (x a) j) (x j) : ℂ) =
                ∏ j ∈ rest.toFinset, star (i₀.symm (z j) (x j) : ℂ) := by
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              have hja : j ≠ a := fun h ↦ ha_not (h ▸ List.mem_toFinset.mp hj)
              simp [hja]
            rw [hprod_eq]; ring
          · intro y _ hy
            by_cases hrest_ok : ∀ j ∉ rest, y j = x j
            · have hya : y a = x a := hrest_ok a ha_not
              have hupd_ne : Function.update y a (z a) ≠ z := by
                intro h
                apply hy
                ext r
                by_cases hra : r = a
                · subst hra; simp [hya]
                · simpa [hra] using congrFun h r
              simp [hupd_ne]
            · simp [hrest_ok]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [hcond, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hrest_ok : ∀ j ∉ rest, y j = x j
          · have hupd_ne : Function.update y a (z a) ≠ z := by
              intro h; apply hcond; intro j hj
              have hja : j ≠ a := fun h0 ↦ hj (by simp [h0])
              have hjr : j ∉ rest := fun h0 ↦ hj (by simp [h0])
              have := congrFun h j
              simp only [Function.update_of_ne hja] at this
              rw [← this, hrest_ok j hjr]
            simp [hupd_ne]
          · simp [hrest_ok]
      simp only [PiLp.smul_apply, smul_eq_mul, hlhs_coord, List.length_cons, pow_succ]
      have hrhs : (∑ y : Fin n → G, (if ∀ j ∉ a :: rest, y j = x j then
          ∏ j ∈ (a :: rest).toFinset, star (i₀.symm (y j) (x j) : ℂ) else 0) • ket y).ofLp z =
          if ∀ j ∉ a :: rest, z j = x j then
            ∏ j ∈ (a :: rest).toFinset, star (i₀.symm (z j) (x j) : ℂ) else 0 := by
        have hof : ∀ f : (Fin n → G) → ℂ,
            (∑ y : Fin n → G, f y • ket y).ofLp z = ∑ y : Fin n → G, f y * (ket y).ofLp z :=
          fun f ↦ by simp
        rw [hof, Finset.sum_eq_single z]
        · simp [ket_apply]
        · intro y _ hy; simp [ket_apply, Ne.symm hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hrhs]; ring
  apply unitaryOp_ext_ket; intro x
  rw [hgen (List.finRange n) (List.nodup_finRange n) x, fourierGate_ket]
  have hsqrt : ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ ^ (List.finRange n).length =
      ((Real.sqrt (Fintype.card (Fin n → G)) : ℝ) : ℂ)⁻¹ := by
    have hsp : ∀ (k : ℕ) (r : ℝ), 0 ≤ r → Real.sqrt (r ^ k) = Real.sqrt r ^ k := fun k r hr ↦ by
      induction k with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hr m), ih]
    rw [List.length_finRange, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      hsp n _ (Nat.cast_nonneg _), Complex.ofReal_pow, inv_pow]
  rw [hsqrt]
  congr 1
  have htoFin : (List.finRange n).toFinset = Finset.univ := by
    ext j; simp
  have hcond : ∀ y : Fin n → G, (∀ j ∉ List.finRange n, y j = x j) := fun _ j hj ↦
    absurd (List.mem_finRange j) hj
  refine (Fintype.sum_equiv (piDualIso i₀).toEquiv _ _ fun χ ↦ ?_).symm
  simp only [iff_true_intro (hcond _), ↓reduceIte, htoFin]
  congr 1
  have hstar : star (χ x : ℂ) = ∏ j : Fin n, star ((i₀.symm (piDualIso i₀ χ j) (x j) : ℂ)) := by
    have hinv : χ = (piDualIso i₀).symm (piDualIso i₀ χ) := (MulEquiv.symm_apply_apply _ χ).symm
    conv_lhs => rw [hinv]
    change starRingEnd ℂ (Units.coeHom ℂ (∏ j : Fin n, i₀.symm (piDualIso i₀ χ j) (x j))) = _
    rw [map_prod (Units.coeHom ℂ), map_prod (starRingEnd ℂ)]
    rfl
  exact hstar

/-- Decompose any 2-qudit symmetric-bicharacter diagonal gate $(x_j, x_k) \mapsto B(x_j)(x_k)$
into exactly 3 gates (two one-qudit Fourier gates and one two-qudit automorphism gate). -/
private theorem bichar_phase_three_gates {G : Type*} [CommGroup G] [Fintype G] {n : ℕ}
    (j k : Fin n) (hjk : j ≠ k) (i₀ : Char G ≃* G) (B : G →* Char G) :
    let τ : (G × G) ≃* (G × G) :=
      { toFun := fun p ↦ (p.1, i₀ (B p.1) * p.2)
        invFun := fun p ↦ (p.1, (i₀ (B p.1))⁻¹ * p.2)
        left_inv := fun ⟨a, b⟩ ↦ by simp
        right_inv := fun ⟨a, b⟩ ↦ by simp
        map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
          apply Prod.ext
          · rfl
          · change i₀ (B (a₁ * a₂)) * (b₁ * b₂) = i₀ (B a₁) * b₁ * (i₀ (B a₂) * b₂)
            rw [map_mul, map_mul]; ac_rfl }
    evalOneOrTwoCircuit
        [ .oneQudit k (fourierGate i₀)⁻¹
            ((cliffordGroup G).inv_mem (fourierGate_mem_cliffordGroup i₀)),
          .twoQuditAut j k hjk τ,
          .oneQudit k (fourierGate i₀) (fourierGate_mem_cliffordGroup i₀) ] =
      diagPhaseGate (fun x : Fin n → G ↦ charCircle (B (x j)) (x k)) := by
  classical
  intro τ
  apply unitaryOp_ext_ket; intro x
  simp only [evalOneOrTwoCircuit_cons, evalOneOrTwoCircuit_nil, mul_one, evalOneOrTwoGate_oneQudit,
    evalOneOrTwoGate_twoQuditAut, unitaryOp_mul_apply]
  have hstep1 : ((autGate (evalLocalAutStep (.twoQudit j k hjk τ)) : UnitaryOp (Fin n → G)) :
      EuclideanSpace ℂ (Fin n → G) →L[ℂ] EuclideanSpace ℂ (Fin n → G))
      (((oneQuditUnitary k (fourierGate i₀) : UnitaryOp (Fin n → G)) :
        EuclideanSpace ℂ (Fin n → G) →L[ℂ] EuclideanSpace ℂ (Fin n → G)) (ket x)) =
      (B (x j) (x k) : ℂ) •
        (((oneQuditUnitary k (fourierGate i₀) : UnitaryOp (Fin n → G)) :
          EuclideanSpace ℂ (Fin n → G) →L[ℂ] EuclideanSpace ℂ (Fin n → G)) (ket x)) := by
    rw [oneQuditUnitary_ket, map_sum, Finset.smul_sum]
    have hcoeff : ∀ g : G,
        (((fourierGate i₀ : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (x k))).ofLp g) =
          ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ * star ((i₀.symm g (x k) : ℂ)) := fun g ↦ by
      rw [fourierGate_ket]
      have h1 : ((((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ •
          ∑ χ : Char G, star (χ (x k) : ℂ) • ket (i₀ χ)).ofLp g) =
          ((Real.sqrt (Fintype.card G) : ℝ) : ℂ)⁻¹ *
            ∑ χ : Char G, star (χ (x k) : ℂ) * (ket (i₀ χ)).ofLp g := by simp
      rw [h1, Finset.sum_eq_single (i₀.symm g)]
      · simp [ket_apply]
      · intro χ _ hχ
        have hne : g ≠ i₀ χ := fun h ↦ hχ (by rw [h, MulEquiv.symm_apply_apply])
        simp [ket_apply, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    let shift : G ≃ G := Equiv.mulLeft (i₀ (B (x j)))⁻¹
    refine (Fintype.sum_equiv shift _ _ fun g ↦ ?_).symm
    simp only [map_smul, autGate_ket, smul_smul]
    have hupd : evalLocalAutStep (.twoQudit j k hjk τ) (Function.update x k (shift g)) =
        Function.update x k g := by
      ext r
      simp only [evalLocalAutStep_twoQudit_apply, τ, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        Function.update_self, Function.update_of_ne hjk]
      by_cases hrk : r = k
      · subst hrk
        simp only [↓reduceIte, Function.update_self]
        change i₀ (B (x j)) * ((i₀ (B (x j)))⁻¹ * g) = g
        simp
      · by_cases hrj : r = j
        · subst hrj; simp [hrk]
        · simp [hrk, hrj]
    rw [hupd, hcoeff g, hcoeff (shift g)]
    have hshift_char : star ((i₀.symm (shift g) (x k) : ℂ)) =
        (B (x j) (x k) : ℂ) * star ((i₀.symm g (x k) : ℂ)) := by
      change star (((i₀.symm ((i₀ (B (x j)))⁻¹ * g)) (x k) : ℂ)) = _
      rw [map_mul, map_inv, MulEquiv.symm_apply_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
        Units.val_mul, star_mul, ← star_char_eq_inv, star_star, mul_comm]
    rw [hshift_char]
    congr 1
    ring
  rw [hstep1, map_smul, ← unitaryOp_mul_apply, ← oneQuditUnitary_mul, inv_mul_cancel,
    oneQuditUnitary_one, unitaryOp_one_apply, diagPhaseGate_ket, coe_charCircle]

/-- Product expansion of a quadratic form $\xi$ on $G^n$:
$\xi(x) = \left(\prod_j \xi(\iota_j(x_j))\right) \cdot \left(\prod_{j < k} b_\xi(\iota_j(x_j),
\iota_k(x_k))\right)$. -/
private theorem quad_pi_expand {G : Type*} [CommGroup G] {n : ℕ}
    (ξ : QuadraticFormG (Fin n → G)) (x : Fin n → G) :
    ξ x = (∏ j : Fin n, ξ (piSingleHom j (x j))) *
      (∏ p : { p : Fin n × Fin n // p.1 < p.2 },
        ξ.bichar (piSingleHom p.1.1 (x p.1.1)) (piSingleHom p.1.2 (x p.1.2))) := by
  let ι : (j : Fin n) → G →* (Fin n → G) := piSingleHom
  have haux : ∀ (S : Finset (Fin n)),
      ξ (∏ j ∈ S, ι j (x j)) =
        (∏ j ∈ S, ξ (ι j (x j))) *
          ∏ j ∈ S, ∏ k ∈ S.filter (fun k ↦ j < k), ξ.bichar (ι j (x j)) (ι k (x k)) := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hstep : ξ (ι a (x a) * ∏ j ∈ S, ι j (x j)) =
          ξ (ι a (x a)) * ξ (∏ j ∈ S, ι j (x j)) *
            ξ.bichar (ι a (x a)) (∏ j ∈ S, ι j (x j)) := by
        rw [QuadraticFormG.bichar_apply, mul_comm (ξ (_ * _)), ← mul_assoc, mul_inv_cancel, one_mul]
      have hbi_prod : ∀ (T : Finset (Fin n)) (u : Fin n → G),
          ξ.bichar u (∏ j ∈ T, ι j (x j)) = ∏ j ∈ T, ξ.bichar u (ι j (x j)) := by
        intro T u
        rw [← SymBichar.toChar_apply, map_prod]
        simp_rw [SymBichar.toChar_apply]
      rw [hstep, ih, hbi_prod]
      have hsplit_S : ∏ j ∈ S, ξ.bichar (ι a (x a)) (ι j (x j)) =
          (∏ k ∈ S.filter (fun k ↦ a < k), ξ.bichar (ι a (x a)) (ι k (x k))) *
            (∏ j ∈ S.filter (fun j ↦ j < a), ξ.bichar (ι j (x j)) (ι a (x a))) := by
        rw [← Finset.prod_filter_mul_prod_filter_not S (fun k ↦ a < k)]
        congr 1
        have hf_eq : S.filter (fun k ↦ ¬ a < k) = S.filter (fun j ↦ j < a) := by
          ext j; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hjS, hnot⟩
            have hne : j ≠ a := fun h ↦ ha (h ▸ hjS)
            exact ⟨hjS, lt_of_le_of_ne (not_lt.mp hnot) hne⟩
          · rintro ⟨hjS, hlt⟩
            exact ⟨hjS, not_lt.mpr hlt.le⟩
        rw [hf_eq]
        refine Finset.prod_congr rfl fun j _ ↦ ξ.bichar.symm _ _
      have hins_prod :
          ∏ j ∈ insert a S, ∏ k ∈ (insert a S).filter (fun k ↦ j < k),
              ξ.bichar (ι j (x j)) (ι k (x k)) =
          (∏ k ∈ S.filter (fun k ↦ a < k), ξ.bichar (ι a (x a)) (ι k (x k))) *
            ((∏ j ∈ S, ∏ k ∈ S.filter (fun k ↦ j < k), ξ.bichar (ι j (x j)) (ι k (x k))) *
              (∏ j ∈ S.filter (fun j ↦ j < a), ξ.bichar (ι j (x j)) (ι a (x a)))) := by
        rw [Finset.prod_insert ha]
        have hf_a : (insert a S).filter (fun k ↦ a < k) = S.filter (fun k ↦ a < k) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hkS, hlt⟩
            · exact (lt_irrefl _ hlt).elim
            · exact ⟨hkS, hlt⟩
          · rintro ⟨hkS, hlt⟩; exact ⟨Or.inr hkS, hlt⟩
        rw [hf_a]
        congr 1
        have hper_j : ∀ j ∈ S,
            ∏ k ∈ (insert a S).filter (fun k ↦ j < k), ξ.bichar (ι j (x j)) (ι k (x k)) =
            (∏ k ∈ S.filter (fun k ↦ j < k), ξ.bichar (ι j (x j)) (ι k (x k))) *
              (if j < a then ξ.bichar (ι j (x j)) (ι a (x a)) else 1) := by
          intro j hjS
          by_cases hja : j < a
          · have hf : (insert a S).filter (fun k ↦ j < k) =
                insert a (S.filter (fun k ↦ j < k)) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hkS, hlt⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hkS, hlt⟩
              · rintro (rfl | ⟨hkS, hlt⟩)
                · exact ⟨Or.inl rfl, hja⟩
                · exact ⟨Or.inr hkS, hlt⟩
            rw [hf, Finset.prod_insert (by simp [ha]), mul_comm]
            simp only [hja, ↓reduceIte]
          · have hf : (insert a S).filter (fun k ↦ j < k) = S.filter (fun k ↦ j < k) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hkS, hlt⟩
                · exact (hja hlt).elim
                · exact ⟨hkS, hlt⟩
              · rintro ⟨hkS, hlt⟩; exact ⟨Or.inr hkS, hlt⟩
            rw [hf]
            simp only [hja, ↓reduceIte, mul_one]
        rw [Finset.prod_congr rfl hper_j, Finset.prod_mul_distrib, Finset.prod_ite,
          Finset.prod_const_one, mul_one]
      rw [hsplit_S, hins_prod]
      ac_rfl
  have hx : x = ∏ j : Fin n, ι j (x j) := by
    ext r
    rw [Finset.prod_apply, Finset.prod_eq_single r]
    · simp [ι, piSingleHom_apply]
    · intro j _ hjr; simp [ι, piSingleHom_apply, Ne.symm hjr]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  conv_lhs => rw [hx]
  rw [haux Finset.univ]
  congr 1
  rw [Finset.prod_sigma' Finset.univ (fun j : Fin n ↦ Finset.univ.filter (fun k : Fin n ↦ j < k))
    (fun j k ↦ ξ.bichar (ι j (x j)) (ι k (x k)))]
  let e : (Σ j : Fin n, { k : Fin n // j < k }) ≃ { p : Fin n × Fin n // p.1 < p.2 } :=
    { toFun := fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩
      invFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have h1 : ∏ p ∈ Finset.univ.sigma (fun j : Fin n ↦ Finset.univ.filter (fun k : Fin n ↦ j < k)),
      ξ.bichar (ι p.1 (x p.1)) (ι p.2 (x p.2)) =
      ∏ s : Σ j : Fin n, { k : Fin n // j < k }, ξ.bichar (ι s.1 (x s.1)) (ι s.2.1 (x s.2.1)) := by
    refine Finset.prod_bij (fun p hp ↦ ⟨p.1, ⟨p.2,
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h
      have h1' := congrArg Sigma.fst h
      have h2' : p₁.2 = p₂.2 := by
        cases p₁; cases p₂; simp only at h1'; subst h1'
        simpa using h
      exact Sigma.ext h1' (heq_of_eq h2')
    · rintro ⟨j, ⟨k, hjk⟩⟩ _
      exact ⟨⟨j, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩⟩, rfl⟩
    · intro _ _; rfl
  rw [h1]
  exact Fintype.prod_equiv e _ _ (fun _ ↦ rfl)

/-- Decompose a single `ElementaryCliffordGate (Fin n → G)` into at most
`4 * (Nat.log 2 (Fintype.card G) + 1) * (n + 1) ^ 2` one-qudit Clifford and two-qudit
automorphism gates. -/
private theorem decompose_elementary_multi_qudit {G : Type*} [CommGroup G] [Fintype G] (n : ℕ)
    (g : ElementaryCliffordGate (Fin n → G)) :
    ∃ L : List (OneOrTwoQuditGate G n),
      L.length ≤ 4 * (Nat.log 2 (Fintype.card G) + 1) * (n + 1) ^ 2 ∧
      evalOneOrTwoCircuit L = evalElementaryGate g := by
  cases g with
  | aut τ =>
    obtain ⟨L_aut, hlen, hEq⟩ := aut_decompose_local n τ
    refine ⟨L_aut.map localAutStepToGate, ?_, ?_⟩
    · simp only [List.length_map]
      have hn : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
      nlinarith
    · rw [evalOneOrTwoCircuit_localAutList, hEq, evalElementaryGate_aut]
  | fourier i =>
    obtain ⟨i₀, _⟩ := exists_isSymmetricDualIso G
    let τ : (Fin n → G) ≃* (Fin n → G) := (piDualIso i₀).symm.trans i
    obtain ⟨L_aut, hlen, hEq⟩ := aut_decompose_local n τ
    let L_f : List (OneOrTwoQuditGate G n) :=
      (List.finRange n).map
        (fun j ↦ .oneQudit j (fourierGate i₀) (fourierGate_mem_cliffordGroup i₀))
    refine ⟨L_aut.map localAutStepToGate ++ L_f, ?_, ?_⟩
    · simp only [L_f, List.length_append, List.length_map, List.length_finRange]
      have hn1 : n ≤ (n + 1) ^ 2 := by nlinarith
      have hn2 : n ^ 2 ≤ (n + 1) ^ 2 := by nlinarith
      nlinarith
    · rw [evalOneOrTwoCircuit_append, evalOneOrTwoCircuit_localAutList, hEq, fourierGate_piDualIso,
        evalElementaryGate_fourier]
      classical
      apply unitaryOp_ext_ket; intro x
      rw [unitaryOp_mul_apply, fourierGate_ket, fourierGate_ket, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [map_smul, autGate_ket]
      simp [τ]
  | quadPhase ξ =>
    obtain ⟨i₀, _⟩ := exists_isSymmetricDualIso G
    let ι : (j : Fin n) → G →* (Fin n → G) := piSingleHom
    let L_diag : List (OneOrTwoQuditGate G n) :=
      (List.finRange n).map (fun j ↦
        .oneQudit j (quadPhaseGate (pullbackQuad (ι j) ξ)) (quadPhaseGate_mem_cliffordGroup _))
    let pairs : List { p : Fin n × Fin n // p.1 < p.2 } := Finset.univ.toList
    let mkB : { p : Fin n × Fin n // p.1 < p.2 } → (G →* Char G) := fun p ↦
      { toFun := fun g ↦ (ξ.bichar.toChar (ι p.1.1 g)).comp (ι p.1.2)
        map_one' := by
          apply MonoidHom.ext; intro h; simp [SymBichar.toChar_apply]
        map_mul' := fun g₁ g₂ ↦ by
          apply MonoidHom.ext; intro h
          simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, SymBichar.toChar_apply, map_mul]
          rw [ξ.bichar.symm _ (ι p.1.2 h), ← SymBichar.toChar_apply, map_mul,
            SymBichar.toChar_apply, SymBichar.toChar_apply, ξ.bichar.symm (ι p.1.2 h),
            ξ.bichar.symm (ι p.1.2 h)] }
    let mkCross : { p : Fin n × Fin n // p.1 < p.2 } → List (OneOrTwoQuditGate G n) := fun p ↦
      let B := mkB p
      let τ : (G × G) ≃* (G × G) :=
        { toFun := fun q ↦ (q.1, i₀ (B q.1) * q.2)
          invFun := fun q ↦ (q.1, (i₀ (B q.1))⁻¹ * q.2)
          left_inv := fun ⟨a, b⟩ ↦ by simp
          right_inv := fun ⟨a, b⟩ ↦ by simp
          map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
            apply Prod.ext
            · rfl
            · change i₀ (B (a₁ * a₂)) * (b₁ * b₂) = i₀ (B a₁) * b₁ * (i₀ (B a₂) * b₂)
              rw [map_mul, map_mul]; ac_rfl }
      [ .oneQudit p.1.2 (fourierGate i₀)⁻¹
          ((cliffordGroup G).inv_mem (fourierGate_mem_cliffordGroup i₀)),
        .twoQuditAut p.1.1 p.1.2 p.2.ne τ,
        .oneQudit p.1.2 (fourierGate i₀) (fourierGate_mem_cliffordGroup i₀) ]
    let L_cross : List (OneOrTwoQuditGate G n) := (pairs.map mkCross).flatten
    refine ⟨L_diag ++ L_cross, ?_, ?_⟩
    · have hlen_cross : L_cross.length ≤ 3 * (n * (n - 1) / 2) := by
        have hfl : L_cross.length = (pairs.map (fun p ↦ (mkCross p).length)).sum := by
          simp [L_cross, List.length_flatten, List.map_map, Function.comp_def]
        have h3 : pairs.map (fun p ↦ (mkCross p).length) = List.replicate pairs.length 3 := by
          apply List.ext_getElem
          · simp
          · intro idx hi1 hi2
            simp [mkCross]
        rw [hfl, h3, List.sum_replicate, smul_eq_mul, mul_comm]
        have hp_len : pairs.length = n * (n - 1) / 2 := by
          rw [Finset.length_toList, Finset.card_univ, card_strict_upper_pairs]
        rw [hp_len]
      simp only [L_diag, List.length_append, List.length_map, List.length_finRange]
      have hdiv : n * (n - 1) / 2 ≤ n ^ 2 := by
        have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        have h2 : n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ 2
        nlinarith
      nlinarith
    · classical
      apply unitaryOp_ext_ket; intro x
      rw [evalOneOrTwoCircuit_append, unitaryOp_mul_apply, evalElementaryGate_quadPhase,
        quadPhaseGate_ket, quad_pi_expand ξ x, Units.val_mul]
      have hprod_coe : ∀ {α : Type} (s : Finset α) (f : α → ℂˣ),
          ((∏ i ∈ s, f i : ℂˣ) : ℂ) = ∏ i ∈ s, (f i : ℂ) := fun s f ↦ by
        change Units.coeHom ℂ (∏ i ∈ s, f i) = ∏ i ∈ s, Units.coeHom ℂ (f i)
        exact map_prod (Units.coeHom ℂ) f s
      rw [hprod_coe, hprod_coe]
      have hdiag_ket : ∀ (L : List (Fin n)),
          ((evalOneOrTwoCircuit (L.map (fun j ↦
              OneOrTwoQuditGate.oneQudit j (quadPhaseGate (pullbackQuad (ι j) ξ))
                (quadPhaseGate_mem_cliffordGroup _))) : UnitaryOp (Fin n → G)) :
            EuclideanSpace ℂ (Fin n → G) →L[ℂ] EuclideanSpace ℂ (Fin n → G)) (ket x) =
            (L.map (fun j ↦ (ξ (ι j (x j)) : ℂ))).prod • ket x := by
        intro L
        induction L with
        | nil => simp
        | cons j rest ih =>
          rw [List.map_cons, evalOneOrTwoCircuit_cons, unitaryOp_mul_apply, ih, map_smul,
            evalOneOrTwoGate_oneQudit, oneQuditUnitary_quadPhaseGate, quadPhaseGate_ket, smul_smul,
            List.map_cons, List.prod_cons, pullbackQuad_apply, pullbackQuad_apply,
            Pi.evalMonoidHom_apply, mul_comm]
      have hcross_ket : ∀ (P : List { p : Fin n × Fin n // p.1 < p.2 }),
          ((evalOneOrTwoCircuit ((P.map mkCross).flatten) : UnitaryOp (Fin n → G)) :
            EuclideanSpace ℂ (Fin n → G) →L[ℂ] EuclideanSpace ℂ (Fin n → G)) (ket x) =
            (P.map (fun p ↦ (ξ.bichar (ι p.1.1 (x p.1.1)) (ι p.1.2 (x p.1.2)) : ℂ))).prod •
              ket x := by
        intro P
        induction P with
        | nil => simp
        | cons p rest ih =>
          rw [List.map_cons, List.flatten_cons, evalOneOrTwoCircuit_append, unitaryOp_mul_apply,
            ih, map_smul, List.map_cons, List.prod_cons]
          have h3g := bichar_phase_three_gates p.1.1 p.1.2 p.2.ne i₀ (mkB p)
          rw [show evalOneOrTwoCircuit (mkCross p) = _ from h3g, diagPhaseGate_ket, smul_smul,
            mul_comm, coe_charCircle]
          congr 1
          simp only [mkB, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply,
            SymBichar.toChar_apply]
      rw [hcross_ket pairs, map_smul, hdiag_ket (List.finRange n), smul_smul, mul_comm]
      congr 1
      have hd_prod : ((List.finRange n).map (fun j ↦ (ξ (ι j (x j)) : ℂ))).prod =
          ∏ j : Fin n, (ξ (ι j (x j)) : ℂ) := by
        rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList, Multiset.map_coe, Multiset.prod_coe]
        have hfr : (Finset.univ : Finset (Fin n)).toList.Perm (List.finRange n) := by
          rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange n)]
          intro j; simp
        exact (hfr.map _).prod_eq.symm
      have hc_prod : (pairs.map (fun p ↦
          (ξ.bichar (ι p.1.1 (x p.1.1)) (ι p.1.2 (x p.1.2)) : ℂ))).prod =
          ∏ p : { p : Fin n × Fin n // p.1 < p.2 },
            (ξ.bichar (ι p.1.1 (x p.1.1)) (ι p.1.2 (x p.1.2)) : ℂ) := by
        rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList, Multiset.map_coe, Multiset.prod_coe]
      rw [hd_prod, hc_prod]

/-- Repaired Theorem `main-theorem-2` (`main.tex:376-381`): for every finite abelian group $G$ and
every $n \in \mathbb{N}$, every Clifford operator $U \in \mathrm{Cliff}(G^n)$ decomposes (up to
global phase) as a product of at most $108 (\lfloor \log_2 |G| \rfloor + 1)^2 (n + 1)^3$
one-qudit Clifford gates and two-qudit automorphism gates. -/
public theorem clifford_multi_qudit_decomposition {G : Type*} [CommGroup G] [Fintype G] (n : ℕ)
    (U : UnitaryOp (Fin n → G)) (hU : U ∈ cliffordGroup (Fin n → G)) :
    ∃ (ω : Circle) (L : List (OneOrTwoQuditGate G n)),
      L.length ≤ 108 * (Nat.log 2 (Fintype.card G) + 1) ^ 2 * (n + 1) ^ 3 ∧
      U = phaseOp ω * evalOneOrTwoCircuit L := by
  obtain ⟨ω, L_elem, hL_len, hU_eq⟩ := clifford_generating_set_theorem U hU
  have haux : ∀ M : List (ElementaryCliffordGate (Fin n → G)),
      ∃ L : List (OneOrTwoQuditGate G n),
        L.length ≤ M.length * (4 * (Nat.log 2 (Fintype.card G) + 1) * (n + 1) ^ 2) ∧
        evalOneOrTwoCircuit L = evalElementaryCircuit M := by
    intro M
    induction M with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons g rest ih =>
      obtain ⟨Lg, hLg_len, hLg_eq⟩ := decompose_elementary_multi_qudit n g
      obtain ⟨Lrest, hLrest_len, hLrest_eq⟩ := ih
      refine ⟨Lg ++ Lrest, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons]
        nlinarith
      · rw [evalOneOrTwoCircuit_append, hLg_eq, hLrest_eq, evalElementaryCircuit_cons]
  obtain ⟨L, hL_len', hL_eq⟩ := haux L_elem
  refine ⟨ω, L, ?_, by rw [hU_eq, hL_eq]⟩
  have hlog_pow : Nat.log 2 (Fintype.card (Fin n → G)) ≤
      n * (Nat.log 2 (Fintype.card G) + 1) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have hlt : Fintype.card G < 2 ^ (Nat.log 2 (Fintype.card G) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (Fintype.card G)
    have hpow : Fintype.card G ^ n ≤ 2 ^ (n * (Nat.log 2 (Fintype.card G) + 1)) := by
      calc Fintype.card G ^ n ≤ (2 ^ (Nat.log 2 (Fintype.card G) + 1)) ^ n :=
            Nat.pow_le_pow_left hlt.le n
        _ = 2 ^ (n * (Nat.log 2 (Fintype.card G) + 1)) := by rw [← pow_mul, mul_comm]
    by_contra hlt
    push Not at hlt
    have hge : 2 ^ Nat.log 2 (Fintype.card G ^ n) ≤ Fintype.card G ^ n :=
      Nat.pow_log_le_self 2 (pow_ne_zero n Fintype.card_ne_zero)
    have hgt : 2 ^ (n * (Nat.log 2 (Fintype.card G) + 1)) <
        2 ^ Nat.log 2 (Fintype.card G ^ n) := Nat.pow_lt_pow_right (by norm_num) hlt
    omega
  have hM_bound : L_elem.length ≤ 27 * (Nat.log 2 (Fintype.card G) + 1) * (n + 1) := by
    have h1 : 1 ≤ Nat.log 2 (Fintype.card G) + 1 := Nat.succ_pos _
    have h2 : 1 ≤ n + 1 := Nat.succ_pos _
    nlinarith
  have hmul : L_elem.length * (4 * (Nat.log 2 (Fintype.card G) + 1) * (n + 1) ^ 2) ≤
      108 * (Nat.log 2 (Fintype.card G) + 1) ^ 2 * (n + 1) ^ 3 := by
    have hstep := Nat.mul_le_mul_right (4 * (Nat.log 2 (Fintype.card G) + 1) * (n + 1) ^ 2) hM_bound
    calc L_elem.length * (4 * (Nat.log 2 (Fintype.card G) + 1) * (n + 1) ^ 2)
        ≤ 27 * (Nat.log 2 (Fintype.card G) + 1) * (n + 1) *
            (4 * (Nat.log 2 (Fintype.card G) + 1) * (n + 1) ^ 2) := hstep
      _ = 108 * (Nat.log 2 (Fintype.card G) + 1) ^ 2 * (n + 1) ^ 3 := by ring
  exact le_trans hL_len' hmul

end Papers.arxiv_2402_13994
