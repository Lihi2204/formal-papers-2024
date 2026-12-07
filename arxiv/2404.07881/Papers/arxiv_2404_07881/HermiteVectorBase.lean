module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.Hermite
public import Papers.arxiv_2404_07881.MatchCompat
public import Papers.arxiv_2404_07881.TreeDecomposition
public import Papers.arxiv_2404_07881.VectorReduction

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Perm

/-!
# Vector Hermite Classification of Rooted Tree Diagrams (`lem:Ztau-hermite`)

Formalizes the vector part of Lemma `lem:Ztau-hermite` from Jones and Pesenti,
*"Fourier Analysis of Iterative Algorithms"* (`arXiv:2404.07881v2`):

- `VectorDiagram.eqInf_of_multOne_embedding`: any connected order-1 vector diagram whose
  multiplicity-1 edges are the image of a rooted tree $\tau$ under a root-preserving embedding
  reduces via iterated hanging-double-edge removals to $Z_\tau$.
- `oneBranch_mul_rootedTree_eqInf`: for any one-branch tree $\sigma \in \mathcal{S}$ and rooted
  tree $\tau \in \mathcal{T}$,
  $$Z_\sigma \odot Z_\tau \simeq_\infty Z_{\sigma + \tau} +
    (\tau.\mathrm{branches}.\mathrm{count}\;\sigma) \cdot |\mathrm{Aut}(\sigma)| \cdot
    Z_{\tau - \sigma}.$$
- `rootedTree_eqInf_prod_genHermite` (`lem:Ztau-hermite`, vector part): for any rooted tree
  $\tau \in \mathcal{T}$,
  $$Z_\tau \simeq_\infty \prod_{\sigma \in \tau.\mathrm{branches}.\mathrm{toFinset}}
    h_{d_\sigma}(Z_\sigma; |\mathrm{Aut}(\sigma)|).$$
-/

public section

namespace Papers.arxiv_2404_07881

open scoped BigOperators
open Polynomial

/-! ### Section 1: Multiplicity-1 Subgraph Reduction for Connected Vector Diagrams -/

/-- The multiset of edges of multiplicity 1 in `E`. -/
@[expose] def multOneEdges {V : Type*} [DecidableEq V] (E : Multiset (Sym2 V)) :
    Multiset (Sym2 V) :=
  E.filter (fun e ↦ E.count e = 1)

theorem multOneEdges_eq {V : Type*} [DecidableEq V] (E : Multiset (Sym2 V)) :
    multOneEdges E = E.filter (fun e ↦ E.count e = 1) := rfl

theorem multOneEdges_of_nodup {V : Type*} [DecidableEq V] {E : Multiset (Sym2 V)}
    (hnd : E.Nodup) : multOneEdges E = E := by
  refine Multiset.filter_eq_self.mpr fun e he ↦ ?_
  have h1 := Multiset.nodup_iff_count_le_one.mp hnd e
  have hpos := Multiset.count_pos.mpr he
  omega

theorem multOneEdges_erase_double {V : Type*} [DecidableEq V] (E : Multiset (Sym2 V))
    (e₀ : Sym2 V) (hc : E.count e₀ = 2) :
    multOneEdges ((E.erase e₀).erase e₀) = multOneEdges E := by
  let E' := (E.erase e₀).erase e₀
  have hcnt : ∀ e, E'.count e = if e = e₀ then 0 else E.count e := fun e ↦ by
    dsimp only [E']
    by_cases he : e = e₀
    · subst he; rw [ite_eq_left rfl, Multiset.count_erase_self, Multiset.count_erase_self, hc]
    · rw [ite_eq_right he, Multiset.count_erase_of_ne he, Multiset.count_erase_of_ne he]
  rw [Multiset.ext]
  intro e
  simp only [multOneEdges, Multiset.count_filter]
  by_cases he : e = e₀
  · subst he; rw [hcnt e, ite_eq_left rfl, hc]; simp
  · rw [hcnt e, ite_eq_right he]

theorem multOneEdges_map_injOn {V W : Type*} [DecidableEq V] [DecidableEq W]
    (E : Multiset (Sym2 V)) (f : V → W)
    (hinj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.map f = e₂.map f → e₁ = e₂) :
    multOneEdges (E.map (Sym2.map f)) = (multOneEdges E).map (Sym2.map f) := by
  rw [Multiset.ext]
  intro e'
  have hcnt_map : ∀ e ∈ E, (E.map (Sym2.map f)).count (e.map f) = E.count e := fun e he ↦ by
    rw [Multiset.count_map]
    have hf : E.filter (fun x ↦ e.map f = x.map f) = E.filter (fun x ↦ e = x) :=
      Multiset.filter_congr fun x hx ↦ ⟨fun h ↦ hinj e he x hx h, fun h ↦ by rw [h]⟩
    rw [hf, ← Multiset.countP_eq_card_filter]; rfl
  simp only [multOneEdges, Multiset.count_filter]
  by_cases hm : e' ∈ E.map (Sym2.map f)
  · obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hm
    rw [hcnt_map e he]
    by_cases h1 : E.count e = 1
    · rw [ite_eq_left h1, h1]
      rw [Multiset.count_map]
      have hf : (E.filter (fun x ↦ E.count x = 1)).filter (fun x ↦ e.map f = x.map f) =
          (E.filter (fun x ↦ E.count x = 1)).filter (fun x ↦ e = x) :=
        Multiset.filter_congr fun x hx ↦
          ⟨fun h ↦ hinj e he x (Multiset.mem_of_mem_filter hx) h, fun h ↦ by rw [h]⟩
      rw [hf, ← Multiset.countP_eq_card_filter]
      change 1 = (E.filter (fun x ↦ E.count x = 1)).count e
      rw [Multiset.count_filter, ite_eq_left h1, h1]
    · rw [ite_eq_right h1]
      symm
      rw [Multiset.count_eq_zero]
      intro hmem
      obtain ⟨x, hx, hfx⟩ := Multiset.mem_map.mp hmem
      obtain ⟨hxE, hx1⟩ := Multiset.mem_filter.mp hx
      have hEq := hinj x hxE e he hfx
      rw [← hEq] at h1
      exact h1 hx1
  · have hc0 : (E.map (Sym2.map f)).count e' = 0 := Multiset.count_eq_zero.mpr hm
    rw [hc0, ite_eq_right (by omega)]
    symm
    rw [Multiset.count_eq_zero]
    intro hmem
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hmem
    exact hm (Multiset.mem_map_of_mem _ (Multiset.mem_of_mem_filter hx))

/-- If a connected order-1 vector diagram `γ` has a root-preserving embedding `ι` from a rooted
tree `τ` whose edge image equals `multOneEdges γ.edges1`, then `Z_γ ≃_∞ Z_τ`. -/
theorem VectorDiagram.eqInf_of_multOne_embedding (γ τ : VectorDiagram)
    (hconn : γ.IsConnected) (hord : γ.combExponent = 0) (hτ : τ.IsTree)
    (ι : Fin (τ.numNonRoot + 1) ↪ Fin (γ.numNonRoot + 1)) (hι0 : ι 0 = 0)
    (hιE : τ.edges1.map (Sym2.map ι) = multOneEdges γ.edges1) :
    VectorDiagramEqInf (fun _ A i ↦ γ.evalVector A i) (fun _ A i ↦ τ.evalVector A i) := by
  classical
  suffices h : ∀ (k : ℕ) (γ : VectorDiagram), γ.numNonRoot = k →
      γ.IsConnected → γ.combExponent = 0 →
      ∀ (ι : Fin (τ.numNonRoot + 1) ↪ Fin (γ.numNonRoot + 1)), ι 0 = 0 →
        τ.edges1.map (Sym2.map ι) = multOneEdges γ.edges1 →
        VectorDiagramEqInf (fun _ A i ↦ γ.evalVector A i) (fun _ A i ↦ τ.evalVector A i) by
    exact h γ.numNonRoot γ rfl hconn hord ι hι0 hιE
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro γ hk hconn hord ι hι0 hιE
    by_cases htree : γ.IsTree
    · have hmult1 : multOneEdges γ.edges1 = γ.edges1 := multOneEdges_of_nodup htree.1.2.1
      have hE_eq : τ.edges1.map (Sym2.map ι) = γ.edges1 := hιE.trans hmult1
      have hsurj : Function.Surjective ι := by
        intro z
        by_cases hz : z = 0
        · exact ⟨0, hι0.trans hz.symm⟩
        · obtain ⟨e, he, hze⟩ := γ.no_isolated_nonroot z hz
          have he1 : e ∈ γ.edges1 := by
            rcases Multiset.mem_add.mp he with h1 | h2
            · exact h1
            · rw [htree.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
          rw [← hE_eq] at he1
          obtain ⟨e₀, _, rfl⟩ := Multiset.mem_map.mp he1
          obtain ⟨u, _, hu⟩ := Sym2.mem_map.mp hze
          exact ⟨u, hu⟩
      let iso : VectorDiagram.Iso τ γ :=
        { toEquiv := Equiv.ofBijective ι ⟨ι.injective, hsurj⟩
          map_root := hι0
          map_edges1 := hE_eq
          map_edges2 := by simp [hτ.1.1, htree.1.1] }
      have heq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦ γ.evalVector A i) =
          (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦ τ.evalVector A i) := by
        funext n A i; exact (iso.evalVector_eq A i).symm
      rw [heq]; exact VectorDiagramEqInf.refl _
    · have hcond := (connected_combExponent_eq_zero_iff hconn).mp hord
      obtain ⟨u, w, hhang⟩ := exists_hangingDoubleEdge_of_connected_orderOne hconn hcond htree
      have hpos : 0 < γ.numNonRoot := by
        by_contra h0
        have hm0 : γ.numNonRoot = 0 := by omega
        exact hhang.1 (by ext; omega)
      have hw_not_mem : ∀ x : Fin (τ.numNonRoot + 1), ι x ≠ w := by
        intro x hx
        have hx0 : x ≠ 0 := fun h0 ↦ hhang.1 (by rw [← hx, h0, hι0])
        obtain ⟨e, he, hxe⟩ := τ.no_isolated_nonroot x hx0
        have he1 : e ∈ τ.edges1 := by
          rcases Multiset.mem_add.mp he with h1 | h2
          · exact h1
          · rw [hτ.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
        have hmem : e.map ι ∈ multOneEdges γ.edges1 := by
          rw [← hιE]; exact Multiset.mem_map_of_mem _ he1
        obtain ⟨heγ, hcnt1⟩ := Multiset.mem_filter.mp hmem
        have hw_in : w ∈ e.map ι := Sym2.mem_map.mpr ⟨x, hxe, hx⟩
        have heq := hhang.2.2.2.1 (e.map ι) heγ hw_in
        rw [heq, hhang.2.2.1] at hcnt1
        omega
      let γ₀ := γ.removeHangingDoubleEdge u w hhang
      have hγ₀_num : γ₀.numNonRoot = γ.numNonRoot - 1 := rfl
      have hγ₀_lt : γ₀.numNonRoot < k := by omega
      have hγ₀_conn : γ₀.IsConnected := removeHangingDoubleEdge_isConnected hconn hhang
      have hγ₀_exp : γ₀.combExponent = 0 := by
        dsimp only [combExponent_eq, γ₀] at *
        have hV := γ.removeHangingDoubleEdge_numNonRoot hhang
        have hE := γ.removeHangingDoubleEdge_edgeWeight hhang
        have hI := γ.removeHangingDoubleEdge_isolatedSet_card hhang
        omega
      let eDel : { v : Fin (γ.numNonRoot + 1) // v ≠ w } ≃ Fin (γ₀.numNonRoot + 1) :=
        (deleteNonZeroEquiv w hhang.1).trans (finCongr (by omega))
      let mapV : Fin (γ.numNonRoot + 1) → Fin (γ₀.numNonRoot + 1) :=
        fun v ↦ if hv : v = w then 0 else eDel ⟨v, hv⟩
      let ι₀ : Fin (τ.numNonRoot + 1) ↪ Fin (γ₀.numNonRoot + 1) :=
        ⟨fun x ↦ eDel ⟨ι x, hw_not_mem x⟩, fun x₁ x₂ hEq ↦
          ι.injective (congrArg Subtype.val (eDel.injective hEq))⟩
      have hι₀0 : ι₀ 0 = 0 := by
        ext
        change (deleteNonZeroEquiv w hhang.1 ⟨ι 0, hw_not_mem 0⟩).val = 0
        have hsub : (⟨ι 0, hw_not_mem 0⟩ : { v : Fin (γ.numNonRoot + 1) // v ≠ w }) =
            ⟨0, hhang.1.symm⟩ := Subtype.ext hι0
        rw [hsub]
        exact deleteNonZeroEquiv_zero w hhang.1
      have hι₀E : τ.edges1.map (Sym2.map ι₀) = multOneEdges γ₀.edges1 := by
        let rem1 := (γ.edges1.erase s(u, w)).erase s(u, w)
        have hγ₀E : γ₀.edges1 = rem1.map (Sym2.map mapV) := rfl
        have hrem_no_w : ∀ e ∈ rem1, w ∉ e := by
          intro e he hw_in
          have hne : e ≠ s(u, w) := by
            intro hEq; subst hEq
            have hc : rem1.count s(u, w) = 0 := by
              dsimp only [rem1]
              rw [Multiset.count_erase_self, Multiset.count_erase_self, hhang.2.2.1]
            exact (Multiset.count_eq_zero.mp hc) he
          have heγ : e ∈ γ.edges1 :=
            Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase he)
          exact hne (hhang.2.2.2.1 e heγ hw_in)
        have hinj_rem : ∀ e₁ ∈ rem1, ∀ e₂ ∈ rem1,
            e₁.map mapV = e₂.map mapV → e₁ = e₂ := by
          intro e₁ he₁ e₂ he₂ hEq
          have hw₁ := hrem_no_w e₁ he₁
          have hw₂ := hrem_no_w e₂ he₂
          induction e₁ using Sym2.ind with | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with | _ a₂ b₂ =>
          have ha₁ : a₁ ≠ w := fun h ↦ hw₁ (h ▸ Sym2.mem_mk_left _ _)
          have hb₁ : b₁ ≠ w := fun h ↦ hw₁ (h ▸ Sym2.mem_mk_right _ _)
          have ha₂ : a₂ ≠ w := fun h ↦ hw₂ (h ▸ Sym2.mem_mk_left _ _)
          have hb₂ : b₂ ≠ w := fun h ↦ hw₂ (h ▸ Sym2.mem_mk_right _ _)
          simp only [Sym2.map_mk, mapV, dite_eq_right ha₁, dite_eq_right hb₁,
            dite_eq_right ha₂, dite_eq_right hb₂] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h1' : a₁ = a₂ := congrArg Subtype.val (eDel.injective h1)
            have h2' : b₁ = b₂ := congrArg Subtype.val (eDel.injective h2)
            rw [h1', h2']
          · have h1' : a₁ = b₂ := congrArg Subtype.val (eDel.injective h1)
            have h2' : b₁ = a₂ := congrArg Subtype.val (eDel.injective h2)
            rw [h1', h2', Sym2.eq_swap]
        rw [hγ₀E, multOneEdges_map_injOn rem1 mapV hinj_rem,
          multOneEdges_erase_double γ.edges1 s(u, w) hhang.2.2.1, ← hιE, Multiset.map_map]
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ x y =>
        simp only [Function.comp_apply, Sym2.map_mk, mapV,
          dite_eq_right (hw_not_mem x), dite_eq_right (hw_not_mem y)]
        rfl
      have hstep : VectorDiagramEqInf (fun _ A i ↦ γ.evalVector A i)
          (fun _ A i ↦ γ₀.evalVector A i) := by
        have hraw := γ.remove_double_edge_eqInf
          (a := fun _ ↦ (1 : ℝ)) ⟨0, coeffDecayHalf_const 1, by omega⟩ hhang
        simpa only [one_mul] using hraw
      exact VectorDiagramEqInf.trans hstep
        (ih γ₀.numNonRoot hγ₀_lt γ₀ rfl hγ₀_conn hγ₀_exp ι₀ hι₀0 hι₀E)

/-! ### Section 2: Two-Factor Product Rule for One-Branch Trees and Rooted Trees -/

/-- Two-element vector diagram family `(a, t)` indexed by `Fin 2` with definitional reduction. -/
abbrev twoFamV (a t : VectorDiagram) : Fin 2 → VectorDiagram
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => t

theorem graftFamily_twoFamV_bot_iso {k : ℕ} (a : VectorDiagram)
    (b : Fin k → VectorDiagram) :
    Nonempty (VectorDiagram.Iso
      ((VectorDiagram.graftFamily (twoFamV a (VectorDiagram.graftFamily b))).quotientBy ⊥)
      (VectorDiagram.graftFamily (Fin.cons a b))) := by
  classical
  let t := VectorDiagram.graftFamily b
  let f := twoFamV a t
  let G := VectorDiagram.graftFamily f
  let fb : Fin (k + 1) → VectorDiagram := Fin.cons a b
  let H := VectorDiagram.graftFamily fb
  let Q := G.quotientBy (⊥ : Setoid (Fin (G.numNonRoot + 1)))
  let q := rootedQuotientMap (⊥ : Setoid (Fin (G.numNonRoot + 1)))
  have hq_bij : Function.Bijective q :=
    ⟨fun u v h ↦ (rootedQuotientMap_eq_iff ⊥ u v).mp h, rootedQuotientMap_surjective ⊥⟩
  let eqG : Fin (G.numNonRoot + 1) ≃ Fin (Q.numNonRoot + 1) := Equiv.ofBijective q hq_bij
  let eB : (Σ j : Fin k, Fin (b j).numNonRoot) ≃ Fin t.numNonRoot :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, t])
  let eG : (Σ r : Fin 2, Fin (f r).numNonRoot) ≃ Fin G.numNonRoot :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, G])
  let eH : (Σ r : Fin (k + 1), Fin (fb r).numNonRoot) ≃ Fin H.numNonRoot :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, H])
  let eSig : (Σ r : Fin 2, Fin (f r).numNonRoot) ≃
      (Σ r : Fin (k + 1), Fin (fb r).numNonRoot) :=
    { toFun := fun ⟨r, u⟩ ↦
        match r with
        | ⟨0, _⟩ => ⟨0, u⟩
        | ⟨1, _⟩ => ⟨(eB.symm u).1.succ, (eB.symm u).2⟩
      invFun := fun ⟨r, u⟩ ↦
        Fin.cases (motive := fun r ↦ Fin (fb r).numNonRoot → Σ s : Fin 2, Fin (f s).numNonRoot)
          (fun u' ↦ ⟨0, u'⟩) (fun j u' ↦ ⟨1, eB ⟨j, u'⟩⟩) r u
      left_inv := fun ⟨r, u⟩ ↦ by
        rcases r with ⟨_ | _ | m, hm⟩
        · rfl
        · change (⟨1, eB (eB.symm u)⟩ : Σ s : Fin 2, Fin (f s).numNonRoot) = ⟨1, u⟩
          rw [eB.apply_symm_apply]
        · omega
      right_inv := fun ⟨r, u⟩ ↦ by
        cases r using Fin.cases with
        | zero => rfl
        | succ j =>
          change (⟨(eB.symm (eB ⟨j, u⟩)).1.succ, (eB.symm (eB ⟨j, u⟩)).2⟩ :
            Σ s : Fin (k + 1), Fin (fb s).numNonRoot) = ⟨j.succ, u⟩
          rw [eB.symm_apply_apply] }
  let eNonRoot : Fin G.numNonRoot ≃ Fin H.numNonRoot := (eG.symm.trans eSig).trans eH
  let eGH : Fin (G.numNonRoot + 1) ≃ Fin (H.numNonRoot + 1) :=
    { toFun := fun v ↦ Fin.cases 0 (fun u ↦ (eNonRoot u).succ) v
      invFun := fun w ↦ Fin.cases 0 (fun u ↦ (eNonRoot.symm u).succ) w
      left_inv := fun v ↦ by
        cases v using Fin.cases with
        | zero => rfl
        | succ u => simp
      right_inv := fun w ↦ by
        cases w using Fin.cases with
        | zero => rfl
        | succ u => simp }
  let eTot : Fin (Q.numNonRoot + 1) ≃ Fin (H.numNonRoot + 1) := eqG.symm.trans eGH
  have hcomp0 : ∀ u : Fin (a.numNonRoot + 1),
      eGH (graftFamilyIncl f 0 u) =
        graftFamilyIncl (Fin.cons a b) 0 u := fun u ↦ by
    cases u using Fin.cases with
    | zero => rfl
    | succ x =>
      change (eH (eSig (eG.symm (eG ⟨0, x⟩)))).succ = (eH ⟨0, x⟩).succ
      rw [eG.symm_apply_apply]; rfl
  have hcomp1 : ∀ (j : Fin k) (u : Fin ((b j).numNonRoot + 1)),
      eGH (graftFamilyIncl f 1 (graftFamilyIncl b j u)) =
        graftFamilyIncl (Fin.cons a b) j.succ u := fun j u ↦ by
    cases u using Fin.cases with
    | zero => rfl
    | succ x =>
      change (eH (eSig (eG.symm (eG ⟨1, eB ⟨j, x⟩⟩)))).succ = (eH ⟨j.succ, x⟩).succ
      rw [eG.symm_apply_apply]
      change (eH ⟨(eB.symm (eB ⟨j, x⟩)).1.succ, (eB.symm (eB ⟨j, x⟩)).2⟩).succ =
        (eH ⟨j.succ, x⟩).succ
      rw [eB.symm_apply_apply]
  have hmap_M : ∀ (M_a : Multiset (Sym2 (Fin (a.numNonRoot + 1))))
      (M_b : ∀ j : Fin k, Multiset (Sym2 (Fin ((b j).numNonRoot + 1)))),
      (((M_a.map (Sym2.map (graftFamilyIncl f 0)) +
          (∑ j : Fin k, (M_b j).map (Sym2.map (graftFamilyIncl b j))).map
            (Sym2.map (graftFamilyIncl f 1)))).map
        (Sym2.map q)).map (Sym2.map eTot) =
      M_a.map (Sym2.map (graftFamilyIncl (Fin.cons a b) 0)) +
        ∑ j : Fin k, (M_b j).map (Sym2.map (graftFamilyIncl (Fin.cons a b) j.succ)) := by
    intro M_a M_b
    have hcomp_q : ∀ x, eTot (q x) = eGH x := fun x ↦ by
      have hq_inv : eqG.symm (q x) = x := eqG.symm_apply_apply x
      dsimp only [eTot]; rw [Equiv.trans_apply, hq_inv]
    rw [Multiset.map_map, Multiset.map_add, Multiset.map_map, Multiset.map_map,
      multiset_map_finset_sum]
    congr 1
    · refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y =>
      simp only [Function.comp_apply, Sym2.map_mk, hcomp_q, hcomp0]; rfl
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y =>
      simp only [Function.comp_apply, Sym2.map_mk, hcomp_q, hcomp1]; rfl
  refine ⟨{
    toEquiv := eTot
    map_root := by
      have hq0 : eqG 0 = 0 := rootedQuotientMap_zero ⊥
      dsimp only [eTot]; rw [Equiv.trans_apply, ← hq0, eqG.symm_apply_apply]; rfl
    map_edges1 := by
      change (G.edges1.map (Sym2.map q)).map (Sym2.map eTot) = H.edges1
      have hG1 : G.edges1 = a.edges1.map (Sym2.map (graftFamilyIncl f 0)) +
          t.edges1.map (Sym2.map (graftFamilyIncl f 1)) := Fin.sum_univ_two _
      have hH1 : H.edges1 =
          a.edges1.map (Sym2.map (graftFamilyIncl (Fin.cons a b) 0)) +
          ∑ j : Fin k, (b j).edges1.map
            (Sym2.map (graftFamilyIncl (Fin.cons a b) j.succ)) :=
        Fin.sum_univ_succ _
      rw [hG1, hH1]; exact hmap_M a.edges1 (fun j ↦ (b j).edges1)
    map_edges2 := by
      change (G.edges2.map (Sym2.map q)).map (Sym2.map eTot) = H.edges2
      have hG2 : G.edges2 = a.edges2.map (Sym2.map (graftFamilyIncl f 0)) +
          t.edges2.map (Sym2.map (graftFamilyIncl f 1)) := Fin.sum_univ_two _
      have hH2 : H.edges2 =
          a.edges2.map (Sym2.map (graftFamilyIncl (Fin.cons a b) 0)) +
          ∑ j : Fin k, (b j).edges2.map
            (Sym2.map (graftFamilyIncl (Fin.cons a b) j.succ)) :=
        Fin.sum_univ_succ _
      rw [hG2, hH2]; exact hmap_M a.edges2 (fun j ↦ (b j).edges2) }⟩

theorem graftFamilyIncl_injective {k : ℕ} (f : Fin k → VectorDiagram) (r : Fin k) :
    Function.Injective (graftFamilyIncl f r) := by
  classical
  let eF : (Σ j : Fin k, Fin (f j).numNonRoot) ≃ Fin (∑ j, (f j).numNonRoot) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  intro u v h
  cases u using Fin.cases with
  | zero =>
    cases v using Fin.cases with
    | zero => rfl
    | succ v' => exact False.elim (Fin.succ_ne_zero _ h.symm)
  | succ u' =>
    cases v using Fin.cases with
    | zero => exact False.elim (Fin.succ_ne_zero _ h)
    | succ v' =>
      have hinj := eF.injective (Fin.succ_inj.mp h)
      exact congrArg Fin.succ (eq_of_heq (Sigma.mk.inj hinj).2)

theorem graftFamilyIncl_disjoint {k : ℕ} (f : Fin k → VectorDiagram) {r₁ r₂ : Fin k}
    (hne : r₁ ≠ r₂) {u₁ : Fin ((f r₁).numNonRoot + 1)} {u₂ : Fin ((f r₂).numNonRoot + 1)}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) :
    graftFamilyIncl f r₁ u₁ ≠ graftFamilyIncl f r₂ u₂ := by
  classical
  let eF : (Σ j : Fin k, Fin (f j).numNonRoot) ≃ Fin (∑ j, (f j).numNonRoot) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  cases u₁ using Fin.cases with
  | zero => exact False.elim (hu₁ rfl)
  | succ x₁ =>
    cases u₂ using Fin.cases with
    | zero => exact False.elim (hu₂ rfl)
    | succ x₂ =>
      intro h
      have hsig := eF.injective (Fin.succ_inj.mp h)
      exact hne (Sigma.mk.inj hsig).1

theorem graftFamily_vertex_cases {k : ℕ} (f : Fin k → VectorDiagram)
    (w : Fin ((VectorDiagram.graftFamily f).numNonRoot + 1)) :
    w = 0 ∨ ∃ (r : Fin k) (u : Fin (f r).numNonRoot),
      w = graftFamilyIncl f r u.succ := by
  classical
  let eF : (Σ j : Fin k, Fin (f j).numNonRoot) ≃ Fin (∑ j, (f j).numNonRoot) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  cases w using Fin.cases with
  | zero => exact Or.inl rfl
  | succ x =>
    refine Or.inr ⟨(eF.symm x).1, (eF.symm x).2, ?_⟩
    change x.succ = (eF (eF.symm x)).succ
    rw [eF.apply_symm_apply]

theorem graftFamily_connected {k : ℕ} (f : Fin k → VectorDiagram)
    (hf : ∀ r, (f r).IsConnected) : (VectorDiagram.graftFamily f).IsConnected := by
  have hwalk_incl : ∀ (r : Fin k) {u v : Fin ((f r).numNonRoot + 1)},
      (f r).underlyingGraph.Reachable u v →
      (VectorDiagram.graftFamily f).underlyingGraph.Reachable
        (graftFamilyIncl f r u) (graftFamilyIncl f r v) := by
    intro r u v ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hadj _ ih =>
      have hadj' : (VectorDiagram.graftFamily f).underlyingGraph.Adj
          (graftFamilyIncl f r x) (graftFamilyIncl f r y) := by
        refine ⟨fun hEq ↦ hadj.1 (graftFamilyIncl_injective f r hEq), ?_⟩
        have hmk : s(graftFamilyIncl f r x, graftFamilyIncl f r y) =
            s(x, y).map (graftFamilyIncl f r) := rfl
        rw [hmk]
        rcases Multiset.mem_add.mp hadj.2 with h1 | h2
        · refine Multiset.mem_add.mpr (Or.inl ?_)
          change _ ∈ ∑ j : Fin k, (f j).edges1.map (Sym2.map (graftFamilyIncl f j))
          rw [← Multiset.count_pos, multiset_count_finset_sum]
          exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
            ⟨r, Finset.mem_univ r, Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ h1)⟩
        · refine Multiset.mem_add.mpr (Or.inr ?_)
          change _ ∈ ∑ j : Fin k, (f j).edges2.map (Sym2.map (graftFamilyIncl f j))
          rw [← Multiset.count_pos, multiset_count_finset_sum]
          exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
            ⟨r, Finset.mem_univ r, Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ h2)⟩
      exact hadj'.reachable.trans ih
  refine ⟨fun u v ↦ ?_⟩
  have h0u : ∀ w : Fin ((VectorDiagram.graftFamily f).numNonRoot + 1),
      (VectorDiagram.graftFamily f).underlyingGraph.Reachable 0 w := fun w ↦ by
    rcases graftFamily_vertex_cases f w with rfl | ⟨r, x, rfl⟩
    · exact SimpleGraph.Reachable.refl _
    · have h0 : graftFamilyIncl f r 0 = 0 := graftFamilyIncl_zero f r
      rw [← h0]
      exact hwalk_incl r ((hf r).preconnected 0 x.succ)
  exact (h0u u).symm.trans (h0u v)

theorem quotientBy_connected {G : VectorDiagram} (hG : G.IsConnected)
    (R : Setoid (Fin (G.numNonRoot + 1))) : (G.quotientBy R).IsConnected := by
  let q := rootedQuotientMap R
  have hwalk : ∀ {a b : Fin (G.numNonRoot + 1)},
      G.underlyingGraph.Reachable a b → (G.quotientBy R).underlyingGraph.Reachable (q a) (q b) := by
    intro a b ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hadj _ ih =>
      by_cases hEq : q x = q y
      · rwa [hEq]
      · have hadj' : (G.quotientBy R).underlyingGraph.Adj (q x) (q y) := by
          refine ⟨hEq, ?_⟩
          have hmk : s(q x, q y) = s(x, y).map q := rfl
          rw [hmk]
          rcases Multiset.mem_add.mp hadj.2 with h1 | h2
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h1))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2))
        exact hadj'.reachable.trans ih
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨a, rfl⟩ := rootedQuotientMap_surjective R u
  obtain ⟨b, rfl⟩ := rootedQuotientMap_surjective R v
  exact hwalk (hG.preconnected a b)

/-- Collapse map `f(j₀, φ) : V(graftFamily (twoFamV a (graftFamily b))) → V(graftFamily b)`
identifying the one-branch tree `a` with branch `j₀` via `φ : Iso a (b j₀)`. -/
@[expose] noncomputable def collapseMapV {k : ℕ} {a : VectorDiagram} {b : Fin k → VectorDiagram}
    (j₀ : Fin k) (φ : VectorDiagram.Iso a (b j₀)) :
    Fin ((VectorDiagram.graftFamily (twoFamV a (VectorDiagram.graftFamily b))).numNonRoot + 1) →
    Fin ((VectorDiagram.graftFamily b).numNonRoot + 1) :=
  let t := VectorDiagram.graftFamily b
  let f := twoFamV a t
  let eG : (Σ r : Fin 2, Fin (f r).numNonRoot) ≃ Fin (VectorDiagram.graftFamily f).numNonRoot :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  fun w ↦
    Fin.cases 0 (fun x ↦
      match eG.symm x with
      | ⟨⟨0, _⟩, u⟩ => graftFamilyIncl b j₀ (φ.toEquiv u.succ)
      | ⟨⟨1, _⟩, u⟩ => u.succ) w

theorem collapseMapV_zero {k : ℕ} {a : VectorDiagram} {b : Fin k → VectorDiagram}
    (j₀ : Fin k) (φ : VectorDiagram.Iso a (b j₀)) :
    collapseMapV j₀ φ 0 = 0 := rfl

theorem collapseMapV_incl0 {k : ℕ} {a : VectorDiagram} {b : Fin k → VectorDiagram}
    (j₀ : Fin k) (φ : VectorDiagram.Iso a (b j₀)) (u : Fin (a.numNonRoot + 1)) :
    collapseMapV j₀ φ (graftFamilyIncl (twoFamV a (VectorDiagram.graftFamily b)) 0 u)
      = graftFamilyIncl b j₀ (φ.toEquiv u) := by
  classical
  cases u using Fin.cases with
  | zero =>
    change collapseMapV j₀ φ 0 = graftFamilyIncl b j₀ (φ.toEquiv 0)
    rw [collapseMapV_zero, φ.map_root]; rfl
  | succ x =>
    let t := VectorDiagram.graftFamily b
    let f := twoFamV a t
    let eG : (Σ r : Fin 2, Fin (f r).numNonRoot) ≃ Fin (VectorDiagram.graftFamily f).numNonRoot :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
    change (match eG.symm (eG ⟨0, x⟩) with
      | ⟨⟨0, _⟩, u⟩ => graftFamilyIncl b j₀ (φ.toEquiv u.succ)
      | ⟨⟨1, _⟩, u⟩ => u.succ) = _
    rw [eG.symm_apply_apply]

theorem collapseMapV_incl1 {k : ℕ} {a : VectorDiagram} {b : Fin k → VectorDiagram}
    (j₀ : Fin k) (φ : VectorDiagram.Iso a (b j₀))
    (u : Fin ((VectorDiagram.graftFamily b).numNonRoot + 1)) :
    collapseMapV j₀ φ (graftFamilyIncl (twoFamV a (VectorDiagram.graftFamily b)) 1 u)
      = u := by
  classical
  cases u using Fin.cases with
  | zero => rfl
  | succ x =>
    let t := VectorDiagram.graftFamily b
    let f := twoFamV a t
    let eG : (Σ r : Fin 2, Fin (f r).numNonRoot) ≃ Fin (VectorDiagram.graftFamily f).numNonRoot :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
    change (match eG.symm (eG ⟨1, x⟩) with
      | ⟨⟨0, _⟩, u⟩ => graftFamilyIncl b j₀ (φ.toEquiv u.succ)
      | ⟨⟨1, _⟩, u⟩ => u.succ) = _
    rw [eG.symm_apply_apply]

/-- Intersection pattern identifying `a` with branch `j₀` of `graftFamily b` via `φ`. -/
@[expose] noncomputable def patOfIsoV {k : ℕ} {a : VectorDiagram} {b : Fin k → VectorDiagram}
    (j₀ : Fin k) (φ : VectorDiagram.Iso a (b j₀)) :
    IntersectionPattern (twoFamV a (VectorDiagram.graftFamily b)) :=
  ⟨Setoid.ker (collapseMapV j₀ φ), fun r u v h ↦ by
    rcases r with ⟨_ | _ | m, hm⟩
    · have h' : collapseMapV j₀ φ
          (graftFamilyIncl (twoFamV a (VectorDiagram.graftFamily b)) 0 u) =
          collapseMapV j₀ φ
          (graftFamilyIncl (twoFamV a (VectorDiagram.graftFamily b)) 0 v) := h
      rw [collapseMapV_incl0, collapseMapV_incl0] at h'
      exact φ.toEquiv.injective (graftFamilyIncl_injective b j₀ h')
    · have h' : collapseMapV j₀ φ
          (graftFamilyIncl (twoFamV a (VectorDiagram.graftFamily b)) 1 u) =
          collapseMapV j₀ φ
          (graftFamilyIncl (twoFamV a (VectorDiagram.graftFamily b)) 1 v) := h
      rwa [collapseMapV_incl1, collapseMapV_incl1] at h'
    · omega⟩

theorem patOfIsoV_injective {k : ℕ} {a : VectorDiagram} (ha : a.IsOneBranchTree)
    {b : Fin k → VectorDiagram} :
    Function.Injective (fun p : Σ j : Fin k, VectorDiagram.Iso a (b j) ↦
      patOfIsoV p.1 p.2) := by
  rintro ⟨j₁, φ₁⟩ ⟨j₂, φ₂⟩ hEq
  dsimp only at hEq
  have hrel : ∀ u : Fin (a.numNonRoot + 1),
      graftFamilyIncl b j₁ (φ₁.toEquiv u) =
      graftFamilyIncl b j₂ (φ₂.toEquiv u) := fun u ↦ by
    have h1 : (patOfIsoV j₁ φ₁).1.r
        (graftFamilyIncl (twoFamV a (VectorDiagram.graftFamily b)) 0 u)
        (graftFamilyIncl (twoFamV a (VectorDiagram.graftFamily b)) 1
          (graftFamilyIncl b j₁ (φ₁.toEquiv u))) := by
      change collapseMapV j₁ φ₁ _ = collapseMapV j₁ φ₁ _
      rw [collapseMapV_incl0, collapseMapV_incl1]
    rw [hEq] at h1
    change collapseMapV j₂ φ₂ _ = collapseMapV j₂ φ₂ _ at h1
    rw [collapseMapV_incl0, collapseMapV_incl1] at h1
    exact h1.symm
  obtain ⟨u₀, _, _⟩ := oneBranchTree_unique_rootNeighbor ha
  have hu₀ : u₀.succ ≠ 0 := Fin.succ_ne_zero u₀
  have h01 : φ₁.toEquiv u₀.succ ≠ 0 :=
    fun h ↦ hu₀ (φ₁.toEquiv.injective (h.trans φ₁.map_root.symm))
  have h02 : φ₂.toEquiv u₀.succ ≠ 0 :=
    fun h ↦ hu₀ (φ₂.toEquiv.injective (h.trans φ₂.map_root.symm))
  have hj : j₁ = j₂ := by
    by_contra hne
    exact graftFamilyIncl_disjoint b hne h01 h02 (hrel u₀.succ)
  subst hj
  congr 1
  ext u
  exact congrArg Fin.val (graftFamilyIncl_injective b j₁ (hrel u))

theorem patOfIsoV_ne_bot {k : ℕ} {a : VectorDiagram} (ha : a.IsOneBranchTree)
    {b : Fin k → VectorDiagram} (j₀ : Fin k) (φ : VectorDiagram.Iso a (b j₀)) :
    (patOfIsoV j₀ φ).1 ≠ ⊥ := by
  intro hbot
  obtain ⟨u₀, _, _⟩ := oneBranchTree_unique_rootNeighbor ha
  have hu₀ : u₀.succ ≠ 0 := Fin.succ_ne_zero u₀
  have h1 : (patOfIsoV j₀ φ).1.r
      (graftFamilyIncl (twoFamV a (VectorDiagram.graftFamily b)) 0 u₀.succ)
      (graftFamilyIncl (twoFamV a (VectorDiagram.graftFamily b)) 1
        (graftFamilyIncl b j₀ (φ.toEquiv u₀.succ))) := by
    change collapseMapV j₀ φ _ = collapseMapV j₀ φ _
    rw [collapseMapV_incl0, collapseMapV_incl1]
  rw [hbot] at h1
  have h0_ne : graftFamilyIncl b j₀ (φ.toEquiv u₀.succ) ≠ 0 := by
    intro h
    have hφ0 : φ.toEquiv u₀.succ = 0 :=
      graftFamilyIncl_injective b j₀ (h.trans (graftFamilyIncl_zero b j₀).symm)
    exact hu₀ (φ.toEquiv.injective (hφ0.trans φ.map_root.symm))
  exact graftFamilyIncl_disjoint (twoFamV a (VectorDiagram.graftFamily b))
    (by decide : (0 : Fin 2) ≠ 1) hu₀ h0_ne h1

theorem graftFamily_edges_disjoint {k : ℕ} (b : Fin k → VectorDiagram) {j₁ j₂ : Fin k}
    (hne : j₁ ≠ j₂) {e₁ : Sym2 (Fin ((b j₁).numNonRoot + 1))}
    {e₂ : Sym2 (Fin ((b j₂).numNonRoot + 1))}
    (hd₁ : ¬ e₁.IsDiag) :
    e₁.map (graftFamilyIncl b j₁) ≠ e₂.map (graftFamilyIncl b j₂) := by
  intro hEq
  have hex : ∃ v₁ ∈ e₁, v₁ ≠ 0 := by
    induction e₁ using Sym2.ind with | _ x y =>
    by_cases hx : x = 0
    · refine ⟨y, Sym2.mem_mk_right _ _, fun hy ↦ hd₁ ?_⟩
      rw [hx, hy]; exact Sym2.mk_isDiag_iff.mpr rfl
    · exact ⟨x, Sym2.mem_mk_left _ _, hx⟩
  obtain ⟨v₁, hv₁_mem, hv₁0⟩ := hex
  have hmem : graftFamilyIncl b j₁ v₁ ∈ e₂.map (graftFamilyIncl b j₂) := by
    rw [← hEq]; exact Sym2.mem_map.mpr ⟨v₁, hv₁_mem, rfl⟩
  obtain ⟨v₂, _, hv₂Eq⟩ := Sym2.mem_map.mp hmem
  have hv₂0 : v₂ ≠ 0 := fun h0 ↦ hv₁0 (graftFamilyIncl_injective b j₁
    (hv₂Eq.symm.trans (h0 ▸ graftFamilyIncl_zero b j₂) |>.trans (graftFamilyIncl_zero b j₁).symm))
  exact graftFamilyIncl_disjoint b hne.symm hv₂0 hv₁0 hv₂Eq

theorem graftFamily_oneBranch_isTree {k : ℕ} (b : Fin k → VectorDiagram)
    (hb : ∀ j, (b j).IsOneBranchTree) : (VectorDiagram.graftFamily b).IsTree := by
  classical
  let t := VectorDiagram.graftFamily b
  have ht_e2 : t.edges2 = 0 := by
    change ∑ j : Fin k, (b j).edges2.map (Sym2.map (graftFamilyIncl b j)) = 0
    exact Finset.sum_eq_zero fun j _ ↦ by rw [(hb j).1.1.1, Multiset.map_zero]
  have ht_nd : t.edges1.Nodup := by
    refine Multiset.nodup_iff_count_le_one.mpr fun e ↦ ?_
    change (∑ j : Fin k, (b j).edges1.map (Sym2.map (graftFamilyIncl b j))).count e ≤ 1
    rw [multiset_count_finset_sum]
    by_cases hmem : ∃ j, e ∈ (b j).edges1.map (Sym2.map (graftFamilyIncl b j))
    · obtain ⟨j₁, hj₁⟩ := hmem
      have hzero : ∀ j ≠ j₁,
          ((b j).edges1.map (Sym2.map (graftFamilyIncl b j))).count e = 0 := by
        intro j hj
        rw [Multiset.count_eq_zero]; intro hj'
        obtain ⟨e₁, he₁, rfl⟩ := Multiset.mem_map.mp hj₁
        obtain ⟨e₂, _, hEq⟩ := Multiset.mem_map.mp hj'
        exact graftFamily_edges_disjoint b hj.symm ((hb j₁).1.1.2.2 _ he₁) hEq.symm
      rw [Finset.sum_eq_single j₁ (fun j _ hj ↦ hzero j hj)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      have hnd : ((b j₁).edges1.map (Sym2.map (graftFamilyIncl b j₁))).Nodup :=
        (hb j₁).1.1.2.1.map (Sym2.map.injective (graftFamilyIncl_injective b j₁))
      exact Multiset.nodup_iff_count_le_one.mp hnd e
    · push Not at hmem
      have h0 : ∀ j : Fin k,
          ((b j).edges1.map (Sym2.map (graftFamilyIncl b j))).count e = 0 :=
        fun j ↦ Multiset.count_eq_zero.mpr (hmem j)
      simp_rw [h0]; simp
  have ht_ndia : ∀ e ∈ t.edges1, ¬ e.IsDiag := by
    intro e he
    change e ∈ ∑ j : Fin k, (b j).edges1.map (Sym2.map (graftFamilyIncl b j)) at he
    have hpos : 0 < (∑ j : Fin k, (b j).edges1.map (Sym2.map (graftFamilyIncl b j))).count e :=
      Multiset.count_pos.mpr he
    rw [multiset_count_finset_sum] at hpos
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero hj))
    intro hd
    induction e₀ using Sym2.ind with | _ x y =>
    rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd
    exact (hb j).1.1.2.2 _ he₀ (Sym2.mk_isDiag_iff.mpr (graftFamilyIncl_injective b j hd))
  have ht_conn : t.IsConnected := graftFamily_connected b (fun j ↦ (hb j).1.2.1)
  have ht_card : t.edges1.card = t.numNonRoot := by
    change (∑ j : Fin k, (b j).edges1.map (Sym2.map (graftFamilyIncl b j))).card =
      ∑ j : Fin k, (b j).numNonRoot
    rw [Multiset.card_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Multiset.card_map]
    exact (hb j).1.edges1_card
  have hcard_e : Fintype.card t.underlyingGraph.edgeSet = t.numNonRoot := by
    have hbij : t.underlyingGraph.edgeFinset.card = t.edges1.card := by
      rw [← Multiset.toFinset_card_of_nodup ht_nd]
      congr 1; ext e
      simp only [SimpleGraph.mem_edgeFinset, Multiset.mem_toFinset]
      induction e using Sym2.ind with | _ u v =>
      change t.underlyingGraph.Adj u v ↔ s(u, v) ∈ t.edges1
      simp only [VectorDiagram.underlyingGraph_adj_eq, VectorDiagram.allEdges_eq, ht_e2, add_zero]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hEq ↦ ht_ndia _ h (hEq ▸ Sym2.mk_isDiag_iff.mpr rfl), h⟩⟩
    rw [← SimpleGraph.edgeFinset_card, hbij, ht_card]
  exact ⟨⟨ht_e2, ht_nd, ht_ndia⟩, SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨ht_conn, by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      hcard_e]⟩⟩

theorem patOfIsoV_quotient_eqInf {m : ℕ} {a : VectorDiagram} (ha : a.IsOneBranchTree)
    {b : Fin (m + 1) → VectorDiagram} (hb : ∀ j, (b j).IsOneBranchTree)
    (j₀ : Fin (m + 1)) (φ : VectorDiagram.Iso a (b j₀)) :
    let G := VectorDiagram.graftFamily (twoFamV a (VectorDiagram.graftFamily b))
    let γ := G.quotientBy (patOfIsoV j₀ φ).1
    γ.combExponent = 0 ∧
      VectorDiagramEqInf (fun _ A i ↦ γ.evalVector A i)
        (fun _ A i ↦
          (VectorDiagram.graftFamily (fun i : Fin m ↦ b (j₀.succAbove i))).evalVector A i)
    := by
  classical
  intro G γ
  let t := VectorDiagram.graftFamily b
  let q := rootedQuotientMap (patOfIsoV j₀ φ).1
  let f := twoFamV a t
  have hq_eq_iff : ∀ u v, q u = q v ↔ collapseMapV j₀ φ u = collapseMapV j₀ φ v :=
    fun u v ↦ rootedQuotientMap_eq_iff (patOfIsoV j₀ φ).1 u v
  let eQT : Fin (t.numNonRoot + 1) ≃ Fin (γ.numNonRoot + 1) :=
    Equiv.ofBijective (fun y ↦ q (graftFamilyIncl f 1 y))
      ⟨fun y₁ y₂ h ↦ by
        have := (hq_eq_iff _ _).mp h
        rwa [collapseMapV_incl1, collapseMapV_incl1] at this,
       fun z ↦ by
        obtain ⟨w, rfl⟩ := rootedQuotientMap_surjective (patOfIsoV j₀ φ).1 z
        refine ⟨collapseMapV j₀ φ w, (hq_eq_iff _ _).mpr ?_⟩
        rw [collapseMapV_incl1]⟩
  have heQT0 : eQT 0 = 0 := by
    change q (graftFamilyIncl f 1 0) = 0
    have h0 : graftFamilyIncl f 1 0 = 0 := rfl
    rw [h0]; exact rootedQuotientMap_zero _
  have hq_eq : ∀ w, q w = eQT (collapseMapV j₀ φ w) := fun w ↦
    (hq_eq_iff _ _).mpr (by rw [collapseMapV_incl1])
  have hγE2 : γ.edges2 = 0 := by
    change G.edges2.map (Sym2.map q) = 0
    have hG2 : G.edges2 = a.edges2.map (Sym2.map (graftFamilyIncl f 0)) +
        t.edges2.map (Sym2.map (graftFamilyIncl f 1)) := Fin.sum_univ_two _
    have ht2 : t.edges2 = 0 := by
      change ∑ j : Fin (m + 1), (b j).edges2.map (Sym2.map (graftFamilyIncl b j)) = 0
      exact Finset.sum_eq_zero fun j _ ↦ by rw [(hb j).1.1.1, Multiset.map_zero]
    rw [hG2, ha.1.1.1, ht2, Multiset.map_zero, Multiset.map_zero, add_zero, Multiset.map_zero]
  have hγE1 : γ.edges1 =
      (t.edges1 + (b j₀).edges1.map (Sym2.map (graftFamilyIncl b j₀))).map
        (Sym2.map eQT) := by
    change G.edges1.map (Sym2.map q) = _
    have hG1 : G.edges1 = a.edges1.map (Sym2.map (graftFamilyIncl f 0)) +
        t.edges1.map (Sym2.map (graftFamilyIncl f 1)) := Fin.sum_univ_two _
    rw [hG1, Multiset.map_add, Multiset.map_map, Multiset.map_map, Multiset.map_add]
    refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y =>
      simp only [Function.comp_apply, Sym2.map_mk, hq_eq]
      dsimp only [f]; rw [collapseMapV_incl1, collapseMapV_incl1]
    · rw [← φ.map_edges1, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y =>
      simp only [Function.comp_apply, Sym2.map_mk, hq_eq]
      dsimp only [f]; rw [collapseMapV_incl0, collapseMapV_incl0]
  have ht_tree : t.IsTree := graftFamily_oneBranch_isTree b hb
  have hγ_conn : γ.IsConnected :=
    quotientBy_connected (graftFamily_connected f (fun r ↦ by
      rcases r with ⟨_ | _ | n, hn⟩
      · exact ha.1.2.1
      · exact ht_tree.2.1
      · omega)) _
  have hγ_num : γ.numNonRoot = t.numNonRoot := by
    have hcard := Fintype.card_congr eQT
    simp only [Fintype.card_fin] at hcard; omega
  have hγ_e1_card : γ.edges1.card = t.numNonRoot + (b j₀).numNonRoot := by
    rw [hγE1, Multiset.card_map, Multiset.card_add, Multiset.card_map,
      ht_tree.edges1_card, (hb j₀).1.edges1_card]
  have hγ_iso : γ.isolatedSet =
      Finset.univ.image (fun u : Fin (b j₀).numNonRoot ↦
        eQT (graftFamilyIncl b j₀ u.succ)) := by
    let E_t := t.edges1 + (b j₀).edges1.map (Sym2.map (graftFamilyIncl b j₀))
    have hE_γ_all : γ.allEdges = E_t.map (Sym2.map eQT) := by
      simp [VectorDiagram.allEdges_eq, hγE1, hγE2, E_t]
    have hcnt_b : ∀ (j : Fin (m + 1)) (e : Sym2 (Fin ((b j).numNonRoot + 1))),
        e ∈ (b j).edges1 →
        E_t.count (e.map (graftFamilyIncl b j)) = if j = j₀ then 2 else 1 := by
      intro j e he
      have ht_cnt : t.edges1.count (e.map (graftFamilyIncl b j)) = 1 := by
        have hmem : e.map (graftFamilyIncl b j) ∈ t.edges1 := by
          change _ ∈ ∑ r, (b r).edges1.map (Sym2.map (graftFamilyIncl b r))
          rw [← Multiset.count_pos, multiset_count_finset_sum]
          exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
            ⟨j, Finset.mem_univ j, Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ he)⟩
        have hle := Multiset.nodup_iff_count_le_one.mp ht_tree.1.2.1 (e.map (graftFamilyIncl b j))
        have hpos := Multiset.count_pos.mpr hmem
        omega
      dsimp only [E_t]
      rw [Multiset.count_add, ht_cnt]
      by_cases hj : j = j₀
      · subst hj
        rw [ite_eq_left rfl, Multiset.count_map_eq_count' _ _
          (Sym2.map.injective (graftFamilyIncl_injective b j))]
        have hle := Multiset.nodup_iff_count_le_one.mp (hb j).1.1.2.1 e
        have hpos := Multiset.count_pos.mpr he
        omega
      · rw [ite_eq_right hj]
        have h0 : ((b j₀).edges1.map (Sym2.map (graftFamilyIncl b j₀))).count
            (e.map (graftFamilyIncl b j)) = 0 := by
          rw [Multiset.count_eq_zero]; intro hm
          obtain ⟨e₀, he₀, hEq⟩ := Multiset.mem_map.mp hm
          exact graftFamily_edges_disjoint b (Ne.symm hj) ((hb j₀).1.1.2.2 _ he₀) hEq
        omega
    ext z
    simp only [VectorDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hz0, hcond⟩
      obtain ⟨y, rfl⟩ := eQT.surjective z
      have hy0 : y ≠ 0 := fun h ↦ hz0 (h ▸ heQT0)
      rcases graftFamily_vertex_cases b y with rfl | ⟨j, u, rfl⟩
      · exact False.elim (hy0 rfl)
      · by_cases hj : j = j₀
        · subst hj; exact ⟨u, rfl⟩
        · exfalso
          obtain ⟨e, he, hue⟩ := (b j).no_isolated_nonroot u.succ (Fin.succ_ne_zero u)
          have he1 : e ∈ (b j).edges1 := by
            rcases Multiset.mem_add.mp he with h1 | h2
            · exact h1
            · rw [(hb j).1.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
          let e' := (e.map (graftFamilyIncl b j)).map eQT
          have he'_mem : e' ∈ γ.allEdges := by
            rw [hE_γ_all]
            refine Multiset.mem_map_of_mem _ (Multiset.mem_add.mpr (Or.inl ?_))
            change _ ∈ ∑ r, (b r).edges1.map (Sym2.map (graftFamilyIncl b r))
            rw [← Multiset.count_pos, multiset_count_finset_sum]
            exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
              ⟨j, Finset.mem_univ j, Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ he1)⟩
          have hz_in : eQT (graftFamilyIncl b j u.succ) ∈ e' :=
            Sym2.mem_map.mpr ⟨_, Sym2.mem_map.mpr ⟨u.succ, hue, rfl⟩, rfl⟩
          rcases hcond e' he'_mem hz_in with hd | hc2
          · induction e using Sym2.ind with | _ x₁ x₂ =>
            simp only [e', Sym2.map_mk, Sym2.mk_isDiag_iff] at hd
            exact (hb j).1.1.2.2 _ he1
              (Sym2.mk_isDiag_iff.mpr (graftFamilyIncl_injective b j (eQT.injective hd)))
          · rw [hE_γ_all, Multiset.count_map_eq_count' _ _ (Sym2.map.injective eQT.injective),
              hcnt_b j e he1, ite_eq_right hj] at hc2
            omega
    · rintro ⟨u, rfl⟩
      refine ⟨fun h0 ↦ Fin.succ_ne_zero u (graftFamilyIncl_injective b j₀
        (eQT.injective (h0.trans heQT0.symm) |>.trans (graftFamilyIncl_zero b j₀).symm)),
        fun e he hz ↦ ?_⟩
      rw [hE_γ_all] at he ⊢
      obtain ⟨e', he', rfl⟩ := Multiset.mem_map.mp he
      have hy_in : graftFamilyIncl b j₀ u.succ ∈ e' := by
        obtain ⟨v, hv, hvEq⟩ := Sym2.mem_map.mp hz
        rwa [← eQT.injective hvEq]
      have he'_in_j0 : ∃ e₀ ∈ (b j₀).edges1, e' = e₀.map (graftFamilyIncl b j₀) := by
        rcases Multiset.mem_add.mp he' with ht' | hj'
        · change e' ∈ ∑ r, (b r).edges1.map (Sym2.map (graftFamilyIncl b r)) at ht'
          have hpos : 0 < (∑ r, (b r).edges1.map (Sym2.map (graftFamilyIncl b r))).count e' :=
            Multiset.count_pos.mpr ht'
          rw [multiset_count_finset_sum] at hpos
          obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
          obtain ⟨e₀, he₀, rfl⟩ :=
            Multiset.mem_map.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero hj))
          obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hy_in
          have hv0 : v ≠ 0 := fun h0 ↦ Fin.succ_ne_zero u (graftFamilyIncl_injective b j₀
            (hv.symm.trans (h0 ▸ graftFamilyIncl_zero b j)
              |>.trans (graftFamilyIncl_zero b j₀).symm))
          have hjj : j = j₀ := by
            by_contra hne
            exact graftFamilyIncl_disjoint b hne hv0 (Fin.succ_ne_zero u) hv
          subst hjj; exact ⟨e₀, he₀, rfl⟩
        · obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp hj'
          exact ⟨e₀, he₀, rfl⟩
      obtain ⟨e₀, he₀, rfl⟩ := he'_in_j0
      right
      rw [Multiset.count_map_eq_count' _ _ (Sym2.map.injective eQT.injective),
        hcnt_b j₀ e₀ he₀, ite_eq_left rfl]
  have hγ_iso_card : γ.isolatedSet.card = (b j₀).numNonRoot := by
    rw [hγ_iso, Finset.card_image_of_injective _ (fun u₁ u₂ h ↦
      Fin.succ_inj.mp (graftFamilyIncl_injective b j₀ (eQT.injective h))), Finset.card_fin]
  have hγ_exp : γ.combExponent = 0 := by
    dsimp only [VectorDiagram.combExponent_eq, VectorDiagram.edgeWeight_eq]
    have h2c : γ.edges2.card = 0 := by rw [hγE2]; rfl
    omega
  refine ⟨hγ_exp, ?_⟩
  let b' : Fin m → VectorDiagram := fun i ↦ b (j₀.succAbove i)
  let τ' := VectorDiagram.graftFamily b'
  let eB : (Σ j : Fin (m + 1), Fin (b j).numNonRoot) ≃ Fin t.numNonRoot :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, t])
  let eB' : (Σ i : Fin m, Fin (b' i).numNonRoot) ≃ Fin τ'.numNonRoot :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, τ'])
  let ιT : Fin (τ'.numNonRoot + 1) → Fin (t.numNonRoot + 1) :=
    fun v ↦ Fin.cases 0 (fun x ↦ (eB ⟨j₀.succAbove (eB'.symm x).1, (eB'.symm x).2⟩).succ) v
  have hιT_inj : Function.Injective ιT := by
    intro v₁ v₂ h
    cases v₁ using Fin.cases with
    | zero =>
      cases v₂ using Fin.cases with
      | zero => rfl
      | succ x₂ => exact False.elim (Fin.succ_ne_zero _ h.symm)
    | succ x₁ =>
      cases v₂ using Fin.cases with
      | zero => exact False.elim (Fin.succ_ne_zero _ h)
      | succ x₂ =>
        have hsig := eB.injective (Fin.succ_inj.mp h)
        have h1 : (eB'.symm x₁).1 = (eB'.symm x₂).1 :=
          Fin.succAbove_right_injective (Sigma.mk.inj hsig).1
        have h2 : HEq (eB'.symm x₁).2 (eB'.symm x₂).2 := (Sigma.mk.inj hsig).2
        have hEq : eB'.symm x₁ = eB'.symm x₂ := Sigma.ext h1 h2
        exact congrArg Fin.succ (eB'.symm.injective hEq)
  let ι : Fin (τ'.numNonRoot + 1) ↪ Fin (γ.numNonRoot + 1) :=
    ⟨eQT ∘ ιT, eQT.injective.comp hιT_inj⟩
  have hι0 : ι 0 = 0 := by change eQT 0 = 0; exact heQT0
  have hιT_incl : ∀ (i : Fin m) (u : Fin ((b' i).numNonRoot + 1)),
      ιT (graftFamilyIncl b' i u) = graftFamilyIncl b (j₀.succAbove i) u := fun i u ↦ by
    cases u using Fin.cases with
    | zero => rfl
    | succ x =>
      change (eB ⟨j₀.succAbove (eB'.symm (eB' ⟨i, x⟩)).1, (eB'.symm (eB' ⟨i, x⟩)).2⟩).succ =
        (eB ⟨j₀.succAbove i, x⟩).succ
      rw [eB'.symm_apply_apply]
  have hτ'_tree : τ'.IsTree := graftFamily_oneBranch_isTree b' (fun i ↦ hb (j₀.succAbove i))
  have hιE : τ'.edges1.map (Sym2.map ι) = multOneEdges γ.edges1 := by
    let E_t := t.edges1 + (b j₀).edges1.map (Sym2.map (graftFamilyIncl b j₀))
    have hsplit_t : t.edges1 =
        (b j₀).edges1.map (Sym2.map (graftFamilyIncl b j₀)) +
        τ'.edges1.map (Sym2.map ιT) := by
      have hsum_eq : ∑ j : Fin (m + 1), (b j).edges1.map (Sym2.map (graftFamilyIncl b j)) =
          (b j₀).edges1.map (Sym2.map (graftFamilyIncl b j₀)) +
          ∑ i : Fin m, (b (j₀.succAbove i)).edges1.map
            (Sym2.map (graftFamilyIncl b (j₀.succAbove i))) :=
        Fin.sum_univ_succAbove
          (fun j : Fin (m + 1) ↦ (b j).edges1.map (Sym2.map (graftFamilyIncl b j))) j₀
      change ∑ j : Fin (m + 1), (b j).edges1.map (Sym2.map (graftFamilyIncl b j)) = _
      rw [hsum_eq]
      congr 1
      change _ = (∑ i : Fin m, (b' i).edges1.map
        (Sym2.map (graftFamilyIncl b' i))).map (Sym2.map ιT)
      rw [multiset_map_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y =>
      simp only [Function.comp_apply, Sym2.map_mk, hιT_incl]; rfl
    have hE_t_eq : E_t =
        τ'.edges1.map (Sym2.map ιT) +
        (b j₀).edges1.map (Sym2.map (graftFamilyIncl b j₀)) +
        (b j₀).edges1.map (Sym2.map (graftFamilyIncl b j₀)) := by
      dsimp only [E_t]; rw [hsplit_t]; abel
    have hmult1_Et : multOneEdges E_t = τ'.edges1.map (Sym2.map ιT) := by
      let A := τ'.edges1.map (Sym2.map ιT)
      let B := (b j₀).edges1.map (Sym2.map (graftFamilyIncl b j₀))
      have hnd_AB : (B + A).Nodup := hsplit_t ▸ ht_tree.1.2.1
      rw [Multiset.nodup_add] at hnd_AB
      obtain ⟨_, hndA, hdisj⟩ := hnd_AB
      rw [Multiset.ext]; intro e
      simp only [multOneEdges, Multiset.count_filter, hE_t_eq, Multiset.count_add]
      change (if A.count e + B.count e + B.count e = 1 then
        A.count e + B.count e + B.count e else 0) = A.count e
      by_cases heA : e ∈ A
      · have hnotB : e ∉ B := fun heB ↦ Multiset.disjoint_iff_ne.mp hdisj _ heB _ heA rfl
        have hcB : B.count e = 0 := Multiset.count_eq_zero.mpr hnotB
        have hcA1 : A.count e = 1 := by
          have hle := Multiset.nodup_iff_count_le_one.mp hndA e
          have hpos := Multiset.count_pos.mpr heA
          omega
        simp [hcA1, hcB]
      · have hcA0 : A.count e = 0 := Multiset.count_eq_zero.mpr heA
        rw [hcA0]
        split_ifs with h
        · omega
        · rfl
    rw [hγE1, multOneEdges_map_injOn E_t eQT (fun _ _ _ _ h ↦ Sym2.map.injective eQT.injective h),
      hmult1_Et, Multiset.map_map]
    refine Multiset.map_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ x y => rfl
  exact VectorDiagram.eqInf_of_multOne_embedding γ τ' hγ_conn hγ_exp hτ'_tree ι hι0 hιE

end Papers.arxiv_2404_07881
