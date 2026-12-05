module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esme Bajo, Matthias Beck, Andrés R.
   Vindas-Meléndez, "$q$-Chromatic polynomials", arXiv:2403.19573,
   https://arxiv.org/abs/2403.19573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Star
public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
public import Papers.arxiv_2403_19573.QEhrhartOrderPolytope

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_19573.MobiusAndUniqueness

/-!
# $q$-Binomial Expansion, $\beta_j(q)$, and the Gallai–Hasse–Roy–Vitaver Theorem

This module formalizes the $q$-Ehrhart decomposition of $\chi_G^\lambda(q, n)$ over acyclic
orientations (`lem:chiintermsofehr`), the $q$-binomial expansion of $\chi_G^{\mathbf{1}}(q, n)$
(`cor:chibyqbinomials`), the leading coefficient formula for $\widetilde{\chi}_G^{\mathbf{1}}$
(`cor:chibyqbinomialsleadingcoeff`), the $\beta_j(q)$ expansion and chromatic number
characterization, the Gallai–Hasse–Roy–Vitaver theorem via acyclic orientation linear extensions,
and the distinguishing tree example $T_1 = P_4$ versus $T_2 = K_{1,3}$.

## Source correspondence

- `qchromatic.tex` (`arXiv:2403.19573v3`):
  - `lem:chiintermsofehr`, `cor:chibyqbinomials`, `cor:chibyqbinomialsleadingcoeff`, $\beta_j(q)$
    corollary, Gallai–Hasse–Roy–Vitaver remark, and $T_1 = P_4$, $T_2 = K_{1,3}$ example.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2403_19573

section ChiInTermsOfEhr

private lemma sigma_open_eq {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ}
    {ρ₁ ρ₂ : G.AcyclicOrientation}
    {z₁ : (finite_openOrderPolytopeLatticeSet ρ₁.InducedPoset (n + 1)).toFinset}
    {z₂ : (finite_openOrderPolytopeLatticeSet ρ₂.InducedPoset (n + 1)).toFinset}
    (hρ : ρ₁ = ρ₂) (hz : ∀ v : V, z₁.1 ⟨v⟩ = z₂.1 ⟨v⟩) :
    (⟨ρ₁, z₁⟩ : Σ ρ : G.AcyclicOrientation,
      (finite_openOrderPolytopeLatticeSet ρ.InducedPoset (n + 1)).toFinset) = ⟨ρ₂, z₂⟩ := by
  subst hρ
  congr 1
  exact Subtype.ext (funext fun x ↦ hz x.toVertex)

/-- Expressing the weighted $q$-chromatic counting function $\chi_G^\lambda(q, n)$ as a sum of
open order-polytope $q$-Ehrhart counts over all acyclic orientations of $G$ (`lem:chiintermsofehr`).
-/
theorem qChromaticCount_eq_sum_acyclicOrientation_openEhr {V : Type*} [Fintype V]
    (G : SimpleGraph V) (lam : V → ℕ) {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qChromaticCount G lam q n =
      ∑ ρ : G.AcyclicOrientation,
        openQOrderEhrCount ρ.InducedPoset (fun x ↦ lam x.toVertex) q (n + 1) := by
  classical
  rw [qChromaticCount_def]
  let e : G.Coloring (Fin n) ≃ Σ ρ : G.AcyclicOrientation,
      (finite_openOrderPolytopeLatticeSet ρ.InducedPoset (n + 1)).toFinset :=
    { toFun := fun c ↦
        let ρ := SimpleGraph.AcyclicOrientation.ofHeight G (fun v ↦ (c v : ℕ))
          fun u v huv ↦ lt_or_gt_of_ne (Fin.val_injective.ne (c.valid huv))
        let z : ρ.InducedPoset → ℤ := fun x ↦ ((c x.toVertex : ℕ) : ℤ) + 1
        have hz : z ∈ (finite_openOrderPolytopeLatticeSet ρ.InducedPoset (n + 1)).toFinset := by
          rw [Set.Finite.mem_toFinset, mem_openOrderPolytopeLatticeSet]
          refine ⟨fun x ↦ ⟨by positivity, ?_⟩, ?_⟩
          · have hlt : (c x.toVertex : ℕ) < n := (c x.toVertex).isLt
            change ((c x.toVertex : ℕ) : ℤ) + 1 < ((n + 1 : ℕ) : ℤ); omega
          · refine SimpleGraph.AcyclicOrientation.InducedPoset.strictMono_of_adj_lt
              fun u v huv ↦ ?_
            rw [SimpleGraph.AcyclicOrientation.ofHeight_adj_iff] at huv
            change ((c u : ℕ) : ℤ) + 1 < ((c v : ℕ) : ℤ) + 1
            exact_mod_cast Nat.succ_lt_succ huv.2
        ⟨ρ, ⟨z, hz⟩⟩
      invFun := fun ⟨ρ, z, hz⟩ ↦
        have hzmem := mem_openOrderPolytopeLatticeSet.mp ((Set.Finite.mem_toFinset _).mp hz)
        SimpleGraph.Coloring.mk
          (fun v ↦ ⟨(z ⟨v⟩ - 1).toNat, by obtain ⟨h1, h2⟩ := hzmem.1 ⟨v⟩; omega⟩)
          fun {u v} huv hEq ↦ by
            have hval : (z ⟨u⟩ - 1).toNat = (z ⟨v⟩ - 1).toNat := congrArg Fin.val hEq
            obtain ⟨_, _⟩ := hzmem.1 ⟨u⟩; obtain ⟨_, _⟩ := hzmem.1 ⟨v⟩
            rcases ρ.adj_iff_or_rev.mp huv with hdir | hdir <;>
              have := hzmem.2 (SimpleGraph.AcyclicOrientation.InducedPoset.mk_lt_mk_of_adj hdir) <;>
              omega
      left_inv := fun c ↦ by
        ext v; change ((((c v : ℕ) : ℤ) + 1 - 1).toNat : ℕ) = (c v : ℕ); omega
      right_inv := fun ⟨ρ, z, hz⟩ ↦ by
        have hzmem := mem_openOrderPolytopeLatticeSet.mp ((Set.Finite.mem_toFinset _).mp hz)
        refine sigma_open_eq ?_ fun v ↦ ?_
        · apply SimpleGraph.AcyclicOrientation.toDigraph_injective
          ext u v
          rw [SimpleGraph.AcyclicOrientation.ofHeight_adj_iff]
          obtain ⟨_, _⟩ := hzmem.1 ⟨u⟩; obtain ⟨_, _⟩ := hzmem.1 ⟨v⟩
          constructor
          · rintro ⟨huv, hlt⟩
            rcases ρ.adj_iff_or_rev.mp huv with hdir | hdir
            · exact hdir
            · have := hzmem.2 (SimpleGraph.AcyclicOrientation.InducedPoset.mk_lt_mk_of_adj hdir)
              change (z ⟨u⟩ - 1).toNat < (z ⟨v⟩ - 1).toNat at hlt; omega
          · intro hdir
            have := hzmem.2 (SimpleGraph.AcyclicOrientation.InducedPoset.mk_lt_mk_of_adj hdir)
            change _ ∧ (z ⟨u⟩ - 1).toNat < (z ⟨v⟩ - 1).toNat
            exact ⟨ρ.adj_of_toDigraph_adj hdir, by omega⟩
        · obtain ⟨_, _⟩ := hzmem.1 ⟨v⟩
          change (((z ⟨v⟩ - 1).toNat : ℕ) : ℤ) + 1 = z ⟨v⟩; omega }
  rw [Fintype.sum_equiv e _ (fun p ↦ q ^ (∑ x : p.1.InducedPoset,
      lam x.toVertex * (p.2.1 x).toNat))]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [openQOrderEhrCount_def]
    exact Finset.sum_bij (fun i _ ↦ i.1)
      (fun i _ ↦ (Set.Finite.mem_toFinset _).mpr ((Set.Finite.mem_toFinset _).mp i.2))
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ⟨⟨z, (Set.Finite.mem_toFinset _).mpr ((Set.Finite.mem_toFinset _).mp hz)⟩,
        Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  · intro c; congr 1
    exact (Fintype.sum_equiv (SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex _)
      (fun x ↦ lam x.toVertex * (((((c x.toVertex : ℕ) : ℤ) + 1).toNat)))
      (fun v ↦ lam v * ((c v : ℕ) + 1)) fun x ↦ by
        simp only [SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex_apply]; congr 1).symm

end ChiInTermsOfEhr

section ChiByQBinomials

private lemma sum_fin_val_eq_choose_two (d : ℕ) :
    ∑ i : Fin d, (i : ℕ) = d.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) d, Finset.sum_range_id, Nat.choose_two_right]

private lemma descentCount_eq_zero_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ.descentCount = 0 ↔ σ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [Equiv.Perm.descentCount_def]⟩
  have hemp : σ.descentSet = ∅ := Finset.card_eq_zero.mp (by rwa [← Equiv.Perm.descentCount_def])
  have hmono : StrictMono (σ : Fin n → Fin n) := by
    have hstep : ∀ k (hk : k + 1 < n), σ ⟨k, Nat.lt_of_succ_lt hk⟩ < σ ⟨k + 1, hk⟩ := by
      intro k hk
      have hnot : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ∉ σ.descentSet := hemp ▸ Finset.notMem_empty _
      rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hnot
      exact lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnot ⟨hk, hlt⟩) fun heq ↦ by
        have hfin := congrArg Fin.val (σ.injective heq); dsimp only at hfin; omega
    intro a b hab
    obtain ⟨k, hk⟩ : ∃ k, (b : ℕ) = (a : ℕ) + (k + 1) :=
      ⟨(b : ℕ) - (a : ℕ) - 1, by have := Fin.lt_def.mp hab; omega⟩
    have hwalk : ∀ r (hr : (a : ℕ) + (r + 1) < n), σ a < σ ⟨(a : ℕ) + (r + 1), hr⟩ := by
      intro r; induction r with
      | zero => intro hr; simpa using hstep (a : ℕ) hr
      | succ r ih => intro hr; exact (ih (by omega)).trans (hstep ((a : ℕ) + (r + 1)) hr)
    exact (Fin.ext hk.symm : (⟨(a : ℕ) + (k + 1), by rw [← hk]; exact b.isLt⟩ : Fin n) = b) ▸
      hwalk k (by rw [← hk]; exact b.isLt)
  have hsymm : StrictMono (σ.symm : Fin n → Fin n) := fun a b hab ↦ by
    by_contra hle; exact not_lt_of_ge (hmono.monotone (le_of_not_gt hle)) (by simpa using hab)
  ext i; exact le_antisymm (by simpa using hsymm.id_le (σ i)) (hmono.id_le i)

/-- Open order-polytope $q$-Ehrhart formula for $\lambda = \mathbf{1}$ in terms of Gaussian
$q$-binomial coefficients (`cor:chibyqbinomials`, single-poset step). -/
theorem openQOrderEhrCount_one_eq_sum_qBinom {P : Type*} [PartialOrder P] [Fintype P]
    {d : ℕ} {ω : P ≃ Fin d} (hω : Order.IsNaturalLabeling ω)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    openQOrderEhrCount P (fun _ ↦ 1) q (n + 1) =
      ∑ σ ∈ Order.jordanHolderSet P ω,
        q ^ ((d + 1).choose 2 - comajIndex σ) * QAnalogue.qBinom q (n + σ.descentCount) d := by
  classical
  have hd : Fintype.card P = d := (Fintype.card_congr ω).trans (Fintype.card_fin d)
  by_cases hP : Nonempty P
  · have hdpos : 0 < d := hd ▸ Fintype.card_pos
    rw [openQOrderEhrCount_eq_sum_jordanHolder hω (fun _ ↦ 1) q (n + 1)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hsum1 : (∑ _ : P, (1 : ℕ)) = d := by simp [hd]
    have hco : comajIndex σ + weightedCoasc ω (fun _ ↦ 1) σ = d.choose 2 := by
      simpa [weightedComaj_one_eq, sum_fin_val_eq_choose_two] using
        weightedComaj_add_weightedCoasc ω (fun _ ↦ 1) σ
    have htri : d + d.choose 2 = (d + 1).choose 2 := by
      rw [Nat.choose_succ_succ d 1, Nat.choose_one_right, add_comm]
    have hexp : ∑ _ : P, (1 : ℕ) + weightedCoasc ω (fun _ ↦ 1) σ =
        (d + 1).choose 2 - comajIndex σ := by omega
    rw [hexp]; congr 1
    have hda : σ.descentCount + σ.ascentCount = d - 1 := Equiv.Perm.descentCount_add_ascentCount σ
    simp only [permWeightTail_one_eq]
    split_ifs with hle
    · rw [sum_antidiagonalTuple_qBinom]; congr 1; omega
    · exact (QAnalogue.qBinom_eq_zero_of_lt q (by omega)).symm
  · have hEmpty : IsEmpty P := not_nonempty_iff.mp hP
    have hd0 : d = 0 := hd.symm.trans Fintype.card_eq_zero
    have hFinEmpty : IsEmpty (Fin d) := hd0 ▸ Fin.isEmpty
    have hs : Order.jordanHolderSet P ω = {1} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Order.one_mem_jordanHolderSet_of_isNaturalLabeling hω, fun σ _ ↦ Subsingleton.elim σ 1⟩
    have hcomaj : comajIndex (1 : Equiv.Perm (Fin d)) = 0 := by
      simp [comajIndex_def, Equiv.Perm.descentSet_perm_one]
    have hdes : (1 : Equiv.Perm (Fin d)).descentCount = 0 := by
      simp [Equiv.Perm.descentCount_def, Equiv.Perm.descentSet_perm_one]
    rw [openQOrderEhrCount_isEmpty, hs, Finset.sum_singleton, hcomaj, hdes, hd0]; simp

private lemma qChromaticOneCount_eq_qChromaticCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qChromaticOneCount G q n = qChromaticCount G (fun _ ↦ 1) q n := by
  rw [qChromaticOneCount_def, qChromaticCount_def]; simp

/-- Expansion of $\chi_G^{\mathbf{1}}(q, n)$ in terms of Gaussian $q$-binomial coefficients
over any choice of natural labelings of the induced posets (`cor:chibyqbinomials`). -/
theorem qChromaticOneCount_eq_sum_qBinom_of_isNaturalLabeling {V : Type*} [Fintype V]
    (G : SimpleGraph V) (ω : ∀ ρ : G.AcyclicOrientation, ρ.InducedPoset ≃ Fin (Fintype.card V))
    (hω : ∀ ρ : G.AcyclicOrientation, Order.IsNaturalLabeling (ω ρ))
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qChromaticOneCount G q n =
      ∑ ρ : G.AcyclicOrientation,
        ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset (ω ρ),
          q ^ ((Fintype.card V + 1).choose 2 - comajIndex σ) *
            QAnalogue.qBinom q (n + σ.descentCount) (Fintype.card V) := by
  rw [qChromaticOneCount_eq_qChromaticCount, qChromaticCount_eq_sum_acyclicOrientation_openEhr]
  exact Finset.sum_congr rfl fun ρ _ ↦ openQOrderEhrCount_one_eq_sum_qBinom (hω ρ) q n

/-- Canonical expansion of $\chi_G^{\mathbf{1}}(q, n)$ in terms of Gaussian $q$-binomial
coefficients using `Order.naturalLabeling` (`cor:chibyqbinomials`). -/
theorem qChromaticOneCount_eq_sum_qBinom {V : Type*} [Fintype V] (G : SimpleGraph V)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qChromaticOneCount G q n =
      ∑ ρ : G.AcyclicOrientation,
        ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset (Order.naturalLabeling ρ.InducedPoset),
          q ^ ((Fintype.card V + 1).choose 2 - comajIndex σ) *
            QAnalogue.qBinom q (n + σ.descentCount) (Fintype.card V) := by
  rw [qChromaticOneCount_eq_qChromaticCount, qChromaticCount_eq_sum_acyclicOrientation_openEhr]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [openQOrderEhrCount_one_eq_sum_qBinom (Order.isNaturalLabeling_naturalLabeling ρ.InducedPoset)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hc := Fintype.card_congr (SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex ρ)
  have h1 : (Fintype.card ρ.InducedPoset + 1).choose 2 = (Fintype.card V + 1).choose 2 := by
    rw [hc]
  rw [h1]
  exact congrArg (fun d ↦ q ^ ((Fintype.card V + 1).choose 2 - comajIndex σ) *
    QAnalogue.qBinom q (n + σ.descentCount) d) hc

end ChiByQBinomials

section LeadingCoeffByQBinomials

/-- The shifted $q$-binomial polynomial in $x = [n]_q$ whose evaluation at $[n]_q$ equals
$\binom{n + j}{d}_q$. -/
noncomputable def qBinomShiftPoly (d j : ℕ) : Polynomial (RatFunc ℚ) :=
  Polynomial.C (ratFuncQFactorial d)⁻¹ *
    ∏ r ∈ Finset.range d,
      (Polynomial.C (ratFuncQ ^ ((j : ℤ) - (r : ℤ))) * Polynomial.X +
        Polynomial.C (QAnalogue.signedQInt
          (Units.mk0 ratFuncQ ratFuncQ_ne_zero) ((j : ℤ) - (r : ℤ))))

/-- Definitional unfolding of `qBinomShiftPoly`. -/
theorem qBinomShiftPoly_def (d j : ℕ) :
    qBinomShiftPoly d j =
      Polynomial.C (ratFuncQFactorial d)⁻¹ *
        ∏ r ∈ Finset.range d,
          (Polynomial.C (ratFuncQ ^ ((j : ℤ) - (r : ℤ))) * Polynomial.X +
            Polynomial.C (QAnalogue.signedQInt
              (Units.mk0 ratFuncQ ratFuncQ_ne_zero) ((j : ℤ) - (r : ℤ)))) := by
  unfold qBinomShiftPoly; rfl

private lemma qFactorial_mul_prod_range_qInt (m d : ℕ) :
    ratFuncQFactorial m * ∏ r ∈ Finset.range d, ratFuncQInt (m + d - r) =
      ratFuncQFactorial (m + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ']
    have hshift : ∀ r ∈ Finset.range d,
        ratFuncQInt (m + (d + 1) - (r + 1)) = ratFuncQInt (m + d - r) := fun r _ ↦ by
      congr 1; omega
    rw [Finset.prod_congr rfl hshift, Nat.sub_zero, ← mul_assoc, ih, ← add_assoc,
      ratFuncQFactorial_def, ratFuncQFactorial_def, QAnalogue.qFactorial_succ,
      ← ratFuncQFactorial_def, ← ratFuncQInt_def]

/-- Evaluating `qBinomShiftPoly d j` at $[n]_q$ gives $\binom{n + j}{d}_q$. -/
theorem qBinomShiftPoly_eval_ratFuncQInt (d j n : ℕ) :
    (qBinomShiftPoly d j).eval (ratFuncQInt n) = ratFuncQBinom (n + j) d := by
  let u : (RatFunc ℚ)ˣ := Units.mk0 ratFuncQ ratFuncQ_ne_zero
  have hu : (u : RatFunc ℚ) = ratFuncQ := rfl
  have hfac (r : ℕ) :
      ratFuncQ ^ ((j : ℤ) - (r : ℤ)) * ratFuncQInt n +
          QAnalogue.signedQInt u ((j : ℤ) - (r : ℤ)) =
        QAnalogue.signedQInt u ((n + j : ℕ) - (r : ℤ)) := by
    have hadd := QAnalogue.signedQInt_add u ((j : ℤ) - (r : ℤ)) (n : ℤ)
    rw [Units.val_zpow_eq_zpow_val, hu, QAnalogue.signedQInt_natCast, hu, ← ratFuncQInt_def]
      at hadd
    rw [add_comm, ← hadd]; congr 1; omega
  have hprod_congr :
      ∏ r ∈ Finset.range d,
        (ratFuncQ ^ ((j : ℤ) - (r : ℤ)) * ratFuncQInt n +
          QAnalogue.signedQInt (Units.mk0 ratFuncQ ratFuncQ_ne_zero) ((j : ℤ) - (r : ℤ))) =
        ∏ r ∈ Finset.range d, QAnalogue.signedQInt u ((n + j : ℕ) - (r : ℤ)) :=
    Finset.prod_congr rfl fun r _ ↦ hfac r
  rw [qBinomShiftPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [hprod_congr]
  by_cases hlt : n + j < d
  · rw [ratFuncQBinom_def, QAnalogue.qBinom_eq_zero_of_lt _ hlt,
      Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by simp), mul_zero]
  · have hle : d ≤ n + j := not_lt.mp hlt
    have hprod_eq :
        ∏ r ∈ Finset.range d, QAnalogue.signedQInt u ((n + j : ℕ) - (r : ℤ)) =
          ∏ r ∈ Finset.range d, ratFuncQInt (n + j - r) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrlt : r < d := Finset.mem_range.mp hr
      rw [show ((n + j : ℕ) : ℤ) - (r : ℤ) = ((n + j - r : ℕ) : ℤ) by omega,
        QAnalogue.signedQInt_natCast, hu, ratFuncQInt_def]
    have h1 := qFactorial_mul_prod_range_qInt (n + j - d) d
    rw [Nat.sub_add_cancel hle] at h1
    have h2 : ratFuncQFactorial (n + j - d) * (ratFuncQFactorial d * ratFuncQBinom (n + j) d) =
        ratFuncQFactorial (n + j) := by
      rw [ratFuncQBinom_def, ratFuncQFactorial_def, ratFuncQFactorial_def, ratFuncQFactorial_def]
      calc QAnalogue.qFactorial ratFuncQ (n + j - d) *
            (QAnalogue.qFactorial ratFuncQ d * QAnalogue.qBinom ratFuncQ (n + j) d)
        _ = QAnalogue.qBinom ratFuncQ (n + j) d *
              (QAnalogue.qFactorial ratFuncQ d * QAnalogue.qFactorial ratFuncQ (n + j - d)) := by
            ring
        _ = QAnalogue.qFactorial ratFuncQ (n + j) := QAnalogue.qBinom_mul_qFactorial ratFuncQ hle
    have hcancel := mul_left_cancel₀ (ratFuncQFactorial_ne_zero (n + j - d)) (h1.trans h2.symm)
    rw [hprod_eq, hcancel, ← mul_assoc, inv_mul_cancel₀ (ratFuncQFactorial_ne_zero d), one_mul]

private lemma coeff_add_one_of_natDegree_le {R : Type*} [Semiring R]
    {p q : Polynomial R} {k : ℕ} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ 1) :
    (p * q).coeff (k + 1) = p.coeff k * q.coeff 1 := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (k, 1)]
  · intro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_cases hka : k < a
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hka), zero_mul]
    · by_cases h1b : 1 < b
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h1b), mul_zero]
      · exfalso; apply hne; ext <;> dsimp only <;> omega
  · intro hmem; exact False.elim (hmem (Finset.mem_antidiagonal.mpr rfl))

private lemma qBinomShiftPoly_prod_degree_and_coeff (d j : ℕ) :
    let f : ℕ → Polynomial (RatFunc ℚ) := fun r ↦
      Polynomial.C (ratFuncQ ^ ((j : ℤ) - (r : ℤ))) * Polynomial.X +
        Polynomial.C (QAnalogue.signedQInt
          (Units.mk0 ratFuncQ ratFuncQ_ne_zero) ((j : ℤ) - (r : ℤ)))
    (∏ r ∈ Finset.range d, f r).natDegree ≤ d ∧
      (∏ r ∈ Finset.range d, f r).coeff d =
        ratFuncQ ^ ((d : ℤ) * (j : ℤ) - (d.choose 2 : ℤ)) := by
  intro f
  have hf_deg (r : ℕ) : (f r).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
  have hf_coeff (r : ℕ) : (f r).coeff 1 = ratFuncQ ^ ((j : ℤ) - (r : ℤ)) := by simp [f]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ]
    refine ⟨(Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih.1 (hf_deg d)), ?_⟩
    rw [coeff_add_one_of_natDegree_le ih.1 (hf_deg d), ih.2, hf_coeff, ← zpow_add₀ ratFuncQ_ne_zero]
    congr 1
    have hch : (d + 1).choose 2 = d + d.choose 2 := by
      rw [Nat.choose_succ_succ d 1, Nat.choose_one_right]
    push_cast [hch]; ring

/-- `qBinomShiftPoly d j` has degree at most `d`. -/
theorem qBinomShiftPoly_natDegree_le (d j : ℕ) : (qBinomShiftPoly d j).natDegree ≤ d := by
  rw [qBinomShiftPoly_def]
  exact (Polynomial.natDegree_C_mul_le _ _).trans (qBinomShiftPoly_prod_degree_and_coeff d j).1

/-- The coefficient of $X^d$ in `qBinomShiftPoly d j` is
$[d]_q!^{-1} q^{dj - \binom{d}{2}}$. -/
theorem qBinomShiftPoly_coeff_self (d j : ℕ) :
    (qBinomShiftPoly d j).coeff d =
      (ratFuncQFactorial d)⁻¹ * ratFuncQ ^ ((d : ℤ) * (j : ℤ) - (d.choose 2 : ℤ)) := by
  rw [qBinomShiftPoly_def, Polynomial.coeff_C_mul, (qBinomShiftPoly_prod_degree_and_coeff d j).2]

/-- Explicit $q$-binomial polynomial identity for $\widetilde{\chi}_G^{\mathbf{1}}(q, x)$ over
any natural labelings of the induced posets. -/
theorem qChromaticPoly_one_eq_sum_qBinomShiftPoly_of_isNaturalLabeling {V : Type*} [Fintype V]
    (G : SimpleGraph V) (ω : ∀ ρ : G.AcyclicOrientation, ρ.InducedPoset ≃ Fin (Fintype.card V))
    (hω : ∀ ρ : G.AcyclicOrientation, Order.IsNaturalLabeling (ω ρ)) :
    qChromaticPoly G (fun _ ↦ 1) =
      ∑ ρ : G.AcyclicOrientation,
        ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset (ω ρ),
          Polynomial.C (ratFuncQ ^ ((Fintype.card V + 1).choose 2 - comajIndex σ)) *
            qBinomShiftPoly (Fintype.card V) σ.descentCount := by
  refine eq_of_eval_ratFuncQInt_eq_nat fun n ↦ ?_
  rw [qChromaticPoly_eval_ratFuncQInt G fun _ ↦ Nat.one_pos,
    ← qChromaticOneCount_eq_qChromaticCount,
    qChromaticOneCount_eq_sum_qBinom_of_isNaturalLabeling G ω hω ratFuncQ n]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    qBinomShiftPoly_eval_ratFuncQInt, ratFuncQBinom_def]

/-- Leading coefficient formula for $\widetilde{\chi}_G^{\mathbf{1}}(q, x)$ over arbitrary
natural labelings (`cor:chibyqbinomialsleadingcoeff`). -/
theorem qChromaticLeadCoeff_one_eq_of_isNaturalLabeling {V : Type*} [Fintype V]
    (G : SimpleGraph V) (ω : ∀ ρ : G.AcyclicOrientation, ρ.InducedPoset ≃ Fin (Fintype.card V))
    (hω : ∀ ρ : G.AcyclicOrientation, Order.IsNaturalLabeling (ω ρ)) :
    qChromaticLeadCoeff G (fun _ ↦ 1) =
      (ratFuncQFactorial (Fintype.card V))⁻¹ *
        ∑ ρ : G.AcyclicOrientation,
          ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset (ω ρ),
            ratFuncQ ^ (Fintype.card V + σ.majorIndex) := by
  let d := Fintype.card V
  have hsum1 : (∑ _ : V, (1 : ℕ)) = d := by simp [d]
  rw [qChromaticLeadCoeff_def, hsum1,
    qChromaticPoly_one_eq_sum_qBinomShiftPoly_of_isNaturalLabeling G ω hω]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have htri : (d + 1).choose 2 = d + d.choose 2 := by
    rw [Nat.choose_succ_succ d 1, Nat.choose_one_right]
  have hle_comaj : comajIndex σ ≤ (d + 1).choose 2 := by
    have hco : comajIndex σ + weightedCoasc (ω ρ) (fun _ ↦ 1) σ = d.choose 2 := by
      simpa [weightedComaj_one_eq, sum_fin_val_eq_choose_two] using
        weightedComaj_add_weightedCoasc (ω ρ) (fun _ ↦ 1) σ
    omega
  have hmajZ : (comajIndex σ : ℤ) + (σ.majorIndex : ℤ) = (d : ℤ) * (σ.descentCount : ℤ) := by
    exact_mod_cast comajIndex_add_majorIndex σ
  dsimp only [d]
  rw [qBinomShiftPoly_coeff_self,
    ← zpow_natCast ratFuncQ ((Fintype.card V + 1).choose 2 - comajIndex σ),
    mul_left_comm, ← zpow_add₀ ratFuncQ_ne_zero,
    ← zpow_natCast ratFuncQ (Fintype.card V + σ.majorIndex)]
  congr 2
  dsimp only [d] at hmajZ htri hle_comaj
  omega

/-- Canonical leading coefficient formula for $\widetilde{\chi}_G^{\mathbf{1}}(q, x)$
(`cor:chibyqbinomialsleadingcoeff`). -/
theorem qChromaticLeadCoeff_one_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    qChromaticLeadCoeff G (fun _ ↦ 1) =
      (ratFuncQFactorial (Fintype.card V))⁻¹ *
        ∑ ρ : G.AcyclicOrientation,
          ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset (Order.naturalLabeling ρ.InducedPoset),
            ratFuncQ ^ (Fintype.card V + σ.majorIndex) := by
  let hc (ρ : G.AcyclicOrientation) : Fintype.card ρ.InducedPoset = Fintype.card V :=
    Fintype.card_congr (SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex ρ)
  let fc (ρ : G.AcyclicOrientation) : Fin (Fintype.card ρ.InducedPoset) ≃ Fin (Fintype.card V) :=
    finCongr (hc ρ)
  have hfc_val (ρ) (a : Fin (Fintype.card ρ.InducedPoset)) : (fc ρ a : ℕ) = (a : ℕ) :=
    Fin.val_cast (hc ρ) a
  have hfc_symm_val (ρ) (b : Fin (Fintype.card V)) : ((fc ρ).symm b : ℕ) = (b : ℕ) :=
    Fin.val_cast (hc ρ).symm b
  have hfc_lt (ρ) {a b : Fin (Fintype.card ρ.InducedPoset)} : fc ρ a < fc ρ b ↔ a < b := by
    rw [Fin.lt_def, Fin.lt_def, hfc_val, hfc_val]
  let ω (ρ : G.AcyclicOrientation) : ρ.InducedPoset ≃ Fin (Fintype.card V) :=
    (Order.naturalLabeling ρ.InducedPoset).trans (fc ρ)
  have hω : ∀ ρ, Order.IsNaturalLabeling (ω ρ) := fun ρ _ _ hxy ↦
    (hfc_lt ρ).mpr (Order.isNaturalLabeling_naturalLabeling ρ.InducedPoset hxy)
  rw [qChromaticLeadCoeff_one_eq_of_isNaturalLabeling G ω hω]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  let e : Equiv.Perm (Fin (Fintype.card ρ.InducedPoset)) ≃ Equiv.Perm (Fin (Fintype.card V)) :=
    Equiv.permCongr (fc ρ)
  have he_apply (σ) (a) : e σ (fc ρ a) = fc ρ (σ a) := by simp [e]
  have he_symm_ω (σ) (x : ρ.InducedPoset) :
      (e σ).symm (ω ρ x) = fc ρ (σ.symm (Order.naturalLabeling ρ.InducedPoset x)) := by
    rw [Equiv.symm_apply_eq, he_apply, Equiv.apply_symm_apply]; rfl
  symm
  refine Finset.sum_bij (fun σ _ ↦ e σ) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_ fun σ _ ↦ ?_
  · intro σ hσ; rw [Order.mem_jordanHolderSet] at hσ ⊢
    intro i j hij; rw [he_symm_ω, he_symm_ω, hfc_lt]; exact hσ hij
  · intro τ hτ; refine ⟨e.symm τ, ?_, e.apply_symm_apply τ⟩
    rw [Order.mem_jordanHolderSet] at hτ ⊢
    intro i j hij
    rw [← hfc_lt ρ, ← he_symm_ω (e.symm τ) i, ← he_symm_ω (e.symm τ) j, Equiv.apply_symm_apply]
    exact hτ hij
  · congr 2; rw [Equiv.Perm.majorIndex_def, Equiv.Perm.majorIndex_def]
    refine Finset.sum_bij (fun i _ ↦ fc ρ i) ?_ (fun _ _ _ _ h ↦ (fc ρ).injective h) ?_
      fun i _ ↦ by rw [hfc_val]
    · intro i hi; rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hi ⊢
      obtain ⟨hlt, hdesc⟩ := hi
      have hlt' : (fc ρ i : ℕ) + 1 < Fintype.card V := by rw [hfc_val, ← hc ρ]; exact hlt
      have hsucc : (⟨(fc ρ i : ℕ) + 1, hlt'⟩ : Fin (Fintype.card V)) =
          fc ρ ⟨(i : ℕ) + 1, hlt⟩ := Fin.ext (by simp [hfc_val])
      refine ⟨hlt', ?_⟩; rw [hsucc, he_apply, he_apply, hfc_lt]; exact hdesc
    · intro j hj; rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hj
      obtain ⟨hlt, hdesc⟩ := hj
      refine ⟨(fc ρ).symm j, ?_, (fc ρ).apply_symm_apply j⟩
      rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
      have hlt' : ((fc ρ).symm j : ℕ) + 1 < Fintype.card ρ.InducedPoset := by
        rw [hfc_symm_val, hc ρ]; exact hlt
      have hsucc : fc ρ ⟨((fc ρ).symm j : ℕ) + 1, hlt'⟩ = ⟨(j : ℕ) + 1, hlt⟩ :=
        Fin.ext (by simp [hfc_val, hfc_symm_val])
      refine ⟨hlt', (hfc_lt ρ).mp ?_⟩
      rw [← he_apply, ← he_apply, hsucc, (fc ρ).apply_symm_apply]; exact hdesc

end LeadingCoeffByQBinomials

section BetaPolynomials

/-- The polynomial coefficient $\beta_j(q) \in \mathbb{N}[X]$ of $\binom{n + j}{d}_q$ in the
$q$-binomial expansion of $\chi_G^{\mathbf{1}}(q, n)$. -/
noncomputable def betaPoly {V : Type*} [Fintype V] (G : SimpleGraph V) (j : ℕ) : ℕ[X] := by
  classical
  exact ∑ ρ : G.AcyclicOrientation,
    ∑ σ ∈ (Order.jordanHolderSet ρ.InducedPoset
        (Order.naturalLabeling ρ.InducedPoset)).filter (fun σ ↦ σ.descentCount = j),
      Polynomial.X ^ ((Fintype.card V + 1).choose 2 - comajIndex σ)

/-- Definitional unfolding of `betaPoly`. -/
theorem betaPoly_def {V : Type*} [Fintype V] (G : SimpleGraph V) (j : ℕ) :
    betaPoly G j = by
      classical
      exact ∑ ρ : G.AcyclicOrientation,
        ∑ σ ∈ (Order.jordanHolderSet ρ.InducedPoset
            (Order.naturalLabeling ρ.InducedPoset)).filter (fun σ ↦ σ.descentCount = j),
          Polynomial.X ^ ((Fintype.card V + 1).choose 2 - comajIndex σ) := by
  classical
  unfold betaPoly
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Finset.filter_congr_decidable]

/-- For a nonempty graph, `betaPoly G j = 0` whenever `Fintype.card V ≤ j`. -/
theorem betaPoly_eq_zero_of_card_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {j : ℕ} (hj : Fintype.card V ≤ j) : betaPoly G j = 0 := by
  classical
  rw [betaPoly_def]
  refine Finset.sum_eq_zero fun ρ _ ↦ Finset.sum_eq_zero fun σ hσ ↦ ?_
  have hd := Equiv.Perm.descentCount_le_pred σ
  have hc := Fintype.card_congr (SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex ρ)
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hmem := (Finset.mem_filter.mp hσ).2; omega

/-- For any graph (empty or nonempty), `betaPoly G j = 0` whenever `Fintype.card V < j`. -/
theorem betaPoly_eq_zero_of_card_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) {j : ℕ} (hj : Fintype.card V < j) : betaPoly G j = 0 := by
  classical
  rw [betaPoly_def]
  refine Finset.sum_eq_zero fun ρ _ ↦ Finset.sum_eq_zero fun σ hσ ↦ ?_
  have hd := Equiv.Perm.descentCount_le_pred σ
  have hc := Fintype.card_congr (SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex ρ)
  have hmem := (Finset.mem_filter.mp hσ).2; omega

private lemma eval₂_natCastRingHom_one (p : ℕ[X]) :
    p.eval₂ (Nat.castRingHom ℕ) 1 = p.eval 1 := rfl

private lemma eval₂_natCastRingHom_X (p : ℕ[X]) :
    p.eval₂ (Nat.castRingHom ℕ[X]) Polynomial.X = p := by
  have hc : Nat.castRingHom ℕ[X] = (Polynomial.C : ℕ →+* ℕ[X]) := by ext n; simp
  rw [hc, Polynomial.eval₂_C_X]

private lemma poly_nat_eq_zero_of_eval_one_eq_zero {p : ℕ[X]} (h : p.eval 1 = 0) : p = 0 := by
  ext n
  have hsum : p.eval 1 = ∑ i ∈ p.support, p.coeff i := by
    rw [Polynomial.eval_eq_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  by_cases hn : n ∈ p.support
  · have hle : p.coeff n ≤ p.eval 1 := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hn
    simp [Nat.eq_zero_of_le_zero (hle.trans_eq h)]
  · simp [Polynomial.notMem_support_iff.mp hn]

/-- The $\beta_j(q)$ expansion of $\chi_G^{\mathbf{1}}(q, n)$ over any commutative semiring `R`. -/
theorem qChromaticOneCount_eq_sum_betaPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qChromaticOneCount G q n =
      ∑ j ∈ Finset.range (Fintype.card V + 1),
        (betaPoly G j).eval₂ (Nat.castRingHom R) q *
          QAnalogue.qBinom q (n + j) (Fintype.card V) := by
  classical
  rw [qChromaticOneCount_eq_sum_qBinom]
  have hfib (ρ : G.AcyclicOrientation) :
      ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset (Order.naturalLabeling ρ.InducedPoset),
          q ^ ((Fintype.card V + 1).choose 2 - comajIndex σ) *
            QAnalogue.qBinom q (n + σ.descentCount) (Fintype.card V) =
        ∑ j ∈ Finset.range (Fintype.card V + 1),
          ∑ σ ∈ (Order.jordanHolderSet ρ.InducedPoset
              (Order.naturalLabeling ρ.InducedPoset)).filter (fun σ ↦ σ.descentCount = j),
            q ^ ((Fintype.card V + 1).choose 2 - comajIndex σ) *
              QAnalogue.qBinom q (n + j) (Fintype.card V) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (Fintype.card V + 1))
        (g := Equiv.Perm.descentCount) fun σ _ ↦ ?_]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [(Finset.mem_filter.mp hσ).2]
    · have hd := Equiv.Perm.descentCount_le_pred σ
      have hc := Fintype.card_congr (SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex ρ)
      rw [Finset.mem_range]; omega
  simp_rw [hfib]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← Finset.sum_mul]; congr 1
  rw [betaPoly_def]; change _ = (Polynomial.eval₂RingHom (Nat.castRingHom R) q) _
  rw [map_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Triangular uniqueness for expansions in the basis $\binom{n + j}{d}_q$ over any
commutative ring. -/
theorem sum_mul_qBinom_eq_imp {R : Type*} [CommRing R] {q : R} {d : ℕ} {b b' : ℕ → R}
    (h : ∀ n ≤ d, ∑ k ∈ Finset.range (d + 1), b k * QAnalogue.qBinom q (n + k) d =
      ∑ k ∈ Finset.range (d + 1), b' k * QAnalogue.qBinom q (n + k) d) :
    ∀ j ≤ d, b j = b' j := by
  have hind : ∀ m : ℕ, m ≤ d → b (d - m) = b' (d - m) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; have hev := h m hm; let j := d - m
      have hterm (f : ℕ → R) : ∑ k ∈ Finset.range (d + 1), f k * QAnalogue.qBinom q (m + k) d =
          f j + ∑ k ∈ (Finset.range (d + 1)).erase j, f k * QAnalogue.qBinom q (m + k) d := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : j < d + 1))]; congr 1
        rw [show m + j = d by omega, QAnalogue.qBinom_self, mul_one]
      have htail :
          ∑ k ∈ (Finset.range (d + 1)).erase j, b k * QAnalogue.qBinom q (m + k) d =
            ∑ k ∈ (Finset.range (d + 1)).erase j, b' k * QAnalogue.qBinom q (m + k) d := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hk; rw [Finset.mem_range] at hmem
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega), mul_zero, mul_zero]
        · have heq := ih (d - k) (by omega) (by omega)
          rw [show d - (d - k) = k by omega] at heq; rw [heq]
      rw [hterm b, hterm b', htail] at hev; exact add_right_cancel hev
  intro j hj; simpa [show d - (d - j) = j by omega] using hind (d - j) (Nat.sub_le d j)

/-- Exact formula for $\beta_0(q)$ in terms of the number of acyclic orientations. -/
theorem betaPoly_zero_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    betaPoly G 0 =
      Fintype.card G.AcyclicOrientation • Polynomial.X ^ (Fintype.card V + 1).choose 2 := by
  classical
  rw [betaPoly_def]
  have hterm (ρ : G.AcyclicOrientation) :
      (∑ σ ∈ (Order.jordanHolderSet ρ.InducedPoset
            (Order.naturalLabeling ρ.InducedPoset)).filter (fun σ ↦ σ.descentCount = 0),
          (Polynomial.X : ℕ[X]) ^ ((Fintype.card V + 1).choose 2 - comajIndex σ)) =
        (Polynomial.X : ℕ[X]) ^ (Fintype.card V + 1).choose 2 := by
    have hfilt : (Order.jordanHolderSet ρ.InducedPoset
        (Order.naturalLabeling ρ.InducedPoset)).filter (fun σ ↦ σ.descentCount = 0) = {1} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
        ⟨Order.one_mem_jordanHolderSet_of_isNaturalLabeling
          (Order.isNaturalLabeling_naturalLabeling ρ.InducedPoset),
          descentCount_eq_zero_iff.mpr rfl⟩,
        fun σ hσ ↦ descentCount_eq_zero_iff.mp (Finset.mem_filter.mp hσ).2⟩
    have hcomaj : comajIndex (1 : Equiv.Perm (Fin (Fintype.card ρ.InducedPoset))) = 0 := by
      simp [comajIndex_def, Equiv.Perm.descentSet_perm_one]
    rw [hfilt, Finset.sum_singleton, hcomaj, Nat.sub_zero]
  simp_rw [hterm]; simp [Finset.sum_const, Finset.card_univ]

private lemma exists_repeat_of_not_nodup {V : Type*} :
    ∀ {l : List V}, ¬ l.Nodup → ∃ (u : V) (a b c : List V), l = a ++ (u :: b ++ u :: c)
  | [], h => absurd List.nodup_nil h
  | x :: xs, h => by
    rw [List.nodup_cons, not_and_or, not_not] at h
    rcases h with hmem | hnodup
    · obtain ⟨b, c, hxs⟩ := List.append_of_mem hmem
      exact ⟨x, [], b, c, by simpa using congrArg (x :: ·) hxs⟩
    · obtain ⟨u, a, b, c, hxs⟩ := exists_repeat_of_not_nodup hnodup
      exact ⟨u, x :: a, b, c, by simpa using congrArg (x :: ·) hxs⟩

private lemma not_transGen_self_of_isOrientationOf_isAcyclic {V : Type*}
    {G : SimpleGraph V} {D : Digraph V} (horient : D.IsOrientationOf G)
    (hacyc : G.IsAcyclic) (v : V) : ¬ Relation.TransGen D.Adj v v := by
  have hwalk_of_chain : ∀ (a : V) (t : List V), (a :: t).IsChain D.Adj →
      ∃ w : G.Walk a ((a :: t).getLast (List.cons_ne_nil a t)),
        w.support = a :: t ∧ w.length = t.length := by
    intro a t; induction t generalizing a with
    | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
    | cons b t ih =>
      intro hc; obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨w, hs, hl⟩ := ih b h2
      exact ⟨(SimpleGraph.Walk.cons (horient.adj_of_adj h1) w).copy rfl
          (List.getLast_cons (List.cons_ne_nil b t)).symm,
        by rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons, hs],
        by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons, hl, List.length_cons]⟩
  have hchain_of_trans : ∀ {u w : V}, Relation.TransGen D.Adj u w →
      ∃ vs : List V, vs ≠ [] ∧ (u :: vs).IsChain D.Adj ∧ vs.getLast? = some w := by
    intro u w huw; induction huw with
    | @single b h => exact ⟨[b], List.cons_ne_nil _ _, List.isChain_cons_cons.mpr ⟨h, by simp⟩, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨vs, hvs, hch, hlast⟩ := ih
      refine ⟨vs ++ [c], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, by simp⟩
      change ((u :: vs) ++ [c]).IsChain D.Adj
      refine List.IsChain.append hch (by simp) fun x hx y hy ↦ ?_
      have hx' : x = b := by
        rwa [List.getLast?_cons_of_ne_nil hvs, hlast, Option.mem_def, Option.some.injEq, eq_comm]
          at hx
      have hy' : y = c := by simpa [eq_comm] using hy
      exact hx' ▸ hy' ▸ hbc
  have hno_cycle : ∀ n : ℕ, ¬ ∃ (u : V) (us : List V),
      us.length = n ∧ us ≠ [] ∧ (u :: us).IsChain D.Adj ∧ us.getLast? = some u := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro ⟨u, us, rfl, hus, hch, hlast⟩
      have hgl : us.getLast hus = u :=
        Option.some.inj ((List.getLast?_eq_some_getLast hus).symm.trans hlast)
      have hus_eq : us.dropLast ++ [u] = us := by simpa [hgl] using List.dropLast_concat_getLast hus
      have hlen3 : 3 ≤ us.length := by
        match us with
        | [] => exact absurd rfl hus
        | [x] =>
          rw [(by simpa using hlast : x = u)] at hch
          exact absurd (List.isChain_cons_cons.mp hch).1 (horient.isLoopless u)
        | [x, y] =>
          rw [(by simpa using hlast : y = u)] at hch
          obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp hch
          exact absurd (List.isChain_cons_cons.mp h2).1 (horient.isOriented.not_adj_symm h1)
        | _ :: _ :: _ :: _ => simp
      by_cases hnodup : (u :: us.dropLast).Nodup
      · obtain ⟨w₀, hw₀_sup, hw₀_len⟩ := hwalk_of_chain u us hch
        let p : G.Walk u u := w₀.copy rfl ((List.getLast_cons hus).trans hgl)
        have hp_len : 3 ≤ p.length := by rw [SimpleGraph.Walk.length_copy, hw₀_len]; exact hlen3
        have hp_drop_sup : p.dropLast.support = u :: us.dropLast := by
          rw [SimpleGraph.Walk.support_dropLast (SimpleGraph.Walk.not_nil_iff_lt_length.mpr
            (by omega)), SimpleGraph.Walk.support_copy, hw₀_sup, List.dropLast_cons_of_ne_nil hus]
        exact SimpleGraph.isAcyclic_iff_forall_not_isCycle.mp hacyc p
          (SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
            ⟨(SimpleGraph.Walk.isPath_def p.dropLast).mpr (hp_drop_sup ▸ hnodup), hp_len⟩)
      · obtain ⟨w, a, b, c, heq⟩ := exists_repeat_of_not_nodup hnodup
        have hch_pre : (u :: us.dropLast).IsChain D.Adj := (List.isChain_append.mp
          (by simpa [List.cons_append, hus_eq] using hch :
            ((u :: us.dropLast) ++ [u]).IsChain D.Adj)).1
        rw [heq] at hch_pre
        have hch_sub : (w :: (b ++ [w])).IsChain D.Adj := by
          have hmid : ((w :: (b ++ [w])) ++ c).IsChain D.Adj := by
            simpa [List.cons_append, List.append_assoc] using (List.isChain_append.mp hch_pre).2.1
          exact (List.isChain_append.mp hmid).1
        have hlen_lt : (b ++ [w]).length < us.length := by
          have h1 := congrArg List.length heq; have h2 := congrArg List.length hus_eq
          simp only [List.length_cons, List.length_append] at h1 h2 ⊢; omega
        exact ih (b ++ [w]).length hlen_lt ⟨w, b ++ [w], rfl,
          List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), hch_sub, by simp⟩
  intro hvv; obtain ⟨vs, hvs, hch, hlast⟩ := hchain_of_trans hvv
  exact hno_cycle vs.length ⟨v, vs, rfl, hvs, hch, hlast⟩

/-- An acyclic graph $G$ has exactly $2^{|E(G)|}$ acyclic orientations. -/
theorem card_acyclicOrientation_of_isAcyclic {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hacyc : G.IsAcyclic) :
    Fintype.card G.AcyclicOrientation = 2 ^ G.edgeFinset.card := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let orientBool (ρ : G.AcyclicOrientation) (e : G.edgeFinset) : Bool :=
    e.1.lift ⟨fun u v ↦
        if u < v then decide (ρ.toDigraph.Adj u v) else decide (ρ.toDigraph.Adj v u),
      fun u v ↦ by
        rcases lt_trichotomy u v with huv | rfl | hvu
        · simp [huv, lt_asymm huv]
        · simp
        · simp [hvu, lt_asymm hvu]⟩
  let ofBool (f : G.edgeFinset → Bool) : G.AcyclicOrientation :=
    let D : Digraph V := ⟨fun u v ↦ ∃ h : G.Adj u v,
      let b := f ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr h⟩
      (u < v ∧ b = true) ∨ (v < u ∧ b = false)⟩
    have horient : D.IsOrientationOf G := by
      rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      refine ⟨?_, ?_⟩
      · ext u v
        simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
        rintro ⟨h1, c1⟩ ⟨h2, c2⟩
        have heq : (⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr h1⟩ : G.edgeFinset) =
            ⟨s(v, u), SimpleGraph.mem_edgeFinset.mpr h2⟩ := Subtype.ext Sym2.eq_swap
        rw [← heq] at c2
        rcases c1 with ⟨huv, hb1⟩ | ⟨hvu, hb1⟩ <;> rcases c2 with ⟨hvu', hb2⟩ | ⟨huv', hb2⟩
        · exact lt_asymm huv hvu'
        · rw [hb1] at hb2; exact Bool.noConfusion hb2
        · rw [hb1] at hb2; exact Bool.noConfusion hb2
        · exact lt_asymm hvu huv'
      · ext u v
        simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
        refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), fun huv ↦ ?_⟩
        rcases lt_or_gt_of_ne huv.ne with hlt | hgt <;>
          cases hb : f ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv⟩
        · exact Or.inr ⟨huv.symm, Or.inr ⟨hlt, by simpa [Sym2.eq_swap] using hb⟩⟩
        · exact Or.inl ⟨huv, Or.inl ⟨hlt, hb⟩⟩
        · exact Or.inl ⟨huv, Or.inr ⟨hgt, hb⟩⟩
        · exact Or.inr ⟨huv.symm, Or.inl ⟨hgt, by simpa [Sym2.eq_swap] using hb⟩⟩
    ⟨D, horient, Digraph.isAcyclic_iff.mpr fun v ↦
      not_transGen_self_of_isOrientationOf_isAcyclic horient hacyc v⟩
  let eEquiv : G.AcyclicOrientation ≃ (G.edgeFinset → Bool) :=
    { toFun := orientBool
      invFun := ofBool
      left_inv := fun ρ ↦ by
        apply SimpleGraph.AcyclicOrientation.toDigraph_injective
        ext u v; dsimp only [ofBool, orientBool]
        constructor
        · rintro ⟨huv, hcond⟩
          rcases lt_or_gt_of_ne huv.ne with hlt | hgt
          · rcases hcond with ⟨_, hb⟩ | ⟨hgt, _⟩
            · simp only [Sym2.lift_mk, hlt, ↓reduceIte, decide_eq_true_eq] at hb; exact hb
            · exact absurd hlt (lt_asymm hgt)
          · rcases hcond with ⟨hlt, _⟩ | ⟨_, hb⟩
            · exact absurd hgt (lt_asymm hlt)
            · simp only [Sym2.lift_mk, not_lt.mpr hgt.le, ↓reduceIte, decide_eq_false_iff_not] at hb
              exact (ρ.adj_iff_or_rev.mp huv).resolve_right hb
        · intro hdir; have huv := ρ.adj_of_toDigraph_adj hdir; refine ⟨huv, ?_⟩
          rcases lt_or_gt_of_ne huv.ne with hlt | hgt
          · exact Or.inl ⟨hlt, by simp [hlt, hdir]⟩
          · exact Or.inr ⟨hgt, by simp [not_lt.mpr hgt.le, ρ.not_adj_symm hdir]⟩
      right_inv := fun f ↦ by
        funext ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
          dsimp only [orientBool, ofBool]; simp only [Sym2.lift_mk]
          rcases lt_or_gt_of_ne huv.ne with hlt | hgt
          · simp [huv, hlt, lt_asymm hlt]
          · simp [huv.symm, hgt, lt_asymm hgt, Sym2.eq_swap] }
  rw [Fintype.card_congr eEquiv, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- A tree on $d$ vertices has $2^{d - 1}$ acyclic orientations. -/
theorem card_acyclicOrientation_of_isTree {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) :
    Fintype.card T.AcyclicOrientation = 2 ^ (Fintype.card V - 1) := by
  classical
  rw [card_acyclicOrientation_of_isAcyclic T hT.isAcyclic, show T.edgeFinset.card =
    Fintype.card V - 1 by have := hT.card_edgeFinset; omega]

/-- For a tree $T$ on $d$ vertices, $\beta_0(q) = 2^{d - 1} q^{\binom{d + 1}{2}}$. -/
theorem betaPoly_zero_of_isTree {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) :
    betaPoly T 0 = 2 ^ (Fintype.card V - 1) • Polynomial.X ^ (Fintype.card V + 1).choose 2 := by
  classical
  rw [betaPoly_zero_eq, card_acyclicOrientation_of_isTree T hT]

/-- For a nonempty graph $G$ with chromatic number $\xi$, $\beta_j(q) = 0$ for all
$j > |V| - \xi$. -/
theorem betaPoly_eq_zero_of_sub_chromaticNumber_lt {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {j : ℕ} (hj : Fintype.card V - G.chromaticNumber.toNat < j) :
    betaPoly G j = 0 := by
  by_cases hj_le : j ≤ Fintype.card V
  · let ξ := G.chromaticNumber.toNat
    have hcol : G.Colorable ξ := G.colorable_chromaticNumber_of_fintype
    have hpos : 0 < G.chromaticNumber := hcol.chromaticNumber_pos
    have hle_card : G.chromaticNumber ≤ Fintype.card V := G.chromaticNumber_le_card
    have hne_top : G.chromaticNumber ≠ ⊤ := (hle_card.trans_lt (ENat.natCast_lt_top _)).ne
    have hcast : (ξ : ℕ∞) = G.chromaticNumber := ENat.natCast_toNat hne_top
    have hξ_pos : 0 < ξ := Nat.cast_pos.mp (hcast.symm ▸ hpos)
    have hξ_le : ξ ≤ Fintype.card V := ENat.toNat_le_of_le_natCast hle_card
    have hnot : ¬ G.Colorable (ξ - 1) := fun h ↦ by
      have h1 := SimpleGraph.chromaticNumber_le_iff_colorable.mpr h
      rw [← hcast, Nat.cast_le] at h1; omega
    have hEmpty : IsEmpty (G.Coloring (Fin (ξ - 1))) :=
      not_nonempty_iff.mp fun ⟨c⟩ ↦ hnot (by simpa using c.colorable)
    have hzero : qChromaticOneCount G (1 : ℕ) (ξ - 1) = 0 := by
      rw [qChromaticOneCount_eq_qChromaticCount, qChromaticCount_one_left,
        Fintype.card_eq_zero, Nat.cast_zero]
    have hexp := qChromaticOneCount_eq_sum_betaPoly G (1 : ℕ) (ξ - 1)
    rw [hzero] at hexp
    have hterm0 : (betaPoly G j).eval 1 * Nat.choose (ξ - 1 + j) (Fintype.card V) = 0 := by
      symm at hexp; rw [Finset.sum_eq_zero_iff] at hexp
      simpa [eval₂_natCastRingHom_one, QAnalogue.qBinom_one_left] using
        hexp j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le))
    have hch_pos : 0 < Nat.choose (ξ - 1 + j) (Fintype.card V) :=
      Nat.choose_pos (by change Fintype.card V - ξ < j at hj; omega)
    exact poly_nat_eq_zero_of_eval_one_eq_zero ((mul_eq_zero.mp hterm0).resolve_right hch_pos.ne')
  · exact betaPoly_eq_zero_of_card_le G (le_of_not_ge hj_le)

/-- Evaluation of $\beta_{|V| - \xi}(q)$ equals $\chi_G^{\mathbf{1}}(q, \xi)$ for any nonempty
graph $G$ with chromatic number $\xi$. -/
theorem eval₂_betaPoly_sub_chromaticNumber {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {R : Type*} [CommSemiring R] (q : R) :
    (betaPoly G (Fintype.card V - G.chromaticNumber.toNat)).eval₂ (Nat.castRingHom R) q =
      ∑ c : G.Coloring (Fin G.chromaticNumber.toNat), q ^ (∑ v : V, ((c v : ℕ) + 1)) := by
  let ξ := G.chromaticNumber.toNat
  have hcol : G.Colorable ξ := G.colorable_chromaticNumber_of_fintype
  have hpos : 0 < G.chromaticNumber := hcol.chromaticNumber_pos
  have hle_card : G.chromaticNumber ≤ Fintype.card V := G.chromaticNumber_le_card
  have hne_top : G.chromaticNumber ≠ ⊤ := (hle_card.trans_lt (ENat.natCast_lt_top _)).ne
  have hξ_pos : 0 < ξ := Nat.cast_pos.mp ((ENat.natCast_toNat hne_top).symm ▸ hpos)
  have hξ_le : ξ ≤ Fintype.card V := ENat.toNat_le_of_le_natCast hle_card
  rw [← qChromaticOneCount_def, qChromaticOneCount_eq_sum_betaPoly]; symm
  rw [Finset.sum_eq_single (Fintype.card V - ξ)]
  · rw [show ξ + (Fintype.card V - ξ) = Fintype.card V by omega, QAnalogue.qBinom_self, mul_one]
  · intro j _ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega), mul_zero]
    · rw [betaPoly_eq_zero_of_sub_chromaticNumber_lt G hgt, Polynomial.eval₂_zero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- $\beta_{|V| - \xi}(q) \ne 0$ for every nonempty graph $G$. -/
theorem betaPoly_sub_chromaticNumber_ne_zero {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    betaPoly G (Fintype.card V - G.chromaticNumber.toNat) ≠ 0 := by
  intro h0
  have hev := eval₂_betaPoly_sub_chromaticNumber G (1 : ℕ)
  rw [h0, Polynomial.eval₂_zero] at hev
  simp only [one_pow, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hev
  have hne : Nonempty (G.Coloring (Fin G.chromaticNumber.toNat)) :=
    G.colorable_chromaticNumber_of_fintype
  exact Fintype.card_ne_zero hev.symm

/-- $|V| - \xi$ is the largest index $j$ for which $\beta_j(q) \ne 0$. -/
theorem isGreatest_betaPoly_ne_zero {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    IsGreatest {j : ℕ | betaPoly G j ≠ 0} (Fintype.card V - G.chromaticNumber.toNat) :=
  ⟨betaPoly_sub_chromaticNumber_ne_zero G, fun _ hj ↦
    not_lt.mp fun hgt ↦ hj (betaPoly_eq_zero_of_sub_chromaticNumber_lt G hgt)⟩

end BetaPolynomials

section GallaiHasseRoyVitaver

/-- $\beta_j(q) \ne 0$ if and only if some linear extension of an induced poset of an acyclic
orientation of $G$ has exactly $j$ descents. -/
theorem betaPoly_ne_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (j : ℕ) :
    betaPoly G j ≠ 0 ↔
      ∃ (ρ : G.AcyclicOrientation)
          (σ : Equiv.Perm (Fin (Fintype.card ρ.InducedPoset))),
        σ ∈ Order.jordanHolderSet ρ.InducedPoset (Order.naturalLabeling ρ.InducedPoset) ∧
          σ.descentCount = j := by
  classical
  constructor
  · intro hne; by_contra hnot; push Not at hnot; apply hne; rw [betaPoly_def]
    refine Finset.sum_eq_zero fun ρ _ ↦ Finset.sum_eq_zero fun σ hσ ↦ ?_
    obtain ⟨hmem, hdes⟩ := Finset.mem_filter.mp hσ; exact False.elim (hnot ρ σ hmem hdes)
  · rintro ⟨ρ, σ, hmem, hdes⟩ h0
    have hev : (betaPoly G j).eval 1 = 0 := by rw [h0, Polynomial.eval_zero]
    rw [betaPoly_def] at hev
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Finset.sum_const, smul_eq_mul, mul_one] at hev
    let s (ρ : G.AcyclicOrientation) := (Order.jordanHolderSet ρ.InducedPoset
      (Order.naturalLabeling ρ.InducedPoset)).filter fun σ ↦ σ.descentCount = j
    have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ρ)
      (f := fun r ↦ (s r).card)
    have hpos : 0 < (s ρ).card := Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨hmem, hdes⟩⟩
    dsimp only [s] at hle hpos; omega

/-- The largest number of descents among linear extensions of induced posets of acyclic
orientations of $G$ equals $|V| - \chi(G)$. -/
theorem isGreatest_descentCount_jordanHolder {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    IsGreatest
      {m : ℕ | ∃ (ρ : G.AcyclicOrientation)
          (σ : Equiv.Perm (Fin (Fintype.card ρ.InducedPoset))),
        σ ∈ Order.jordanHolderSet ρ.InducedPoset (Order.naturalLabeling ρ.InducedPoset) ∧
          σ.descentCount = m}
      (Fintype.card V - G.chromaticNumber.toNat) := by
  have heq : {m : ℕ | ∃ (ρ : G.AcyclicOrientation)
        (σ : Equiv.Perm (Fin (Fintype.card ρ.InducedPoset))),
      σ ∈ Order.jordanHolderSet ρ.InducedPoset (Order.naturalLabeling ρ.InducedPoset) ∧
        σ.descentCount = m} = {j : ℕ | betaPoly G j ≠ 0} := by
    ext m; exact (betaPoly_ne_zero_iff G m).symm
  rw [heq]; exact isGreatest_betaPoly_ne_zero G

/-- The smallest number of ascents among linear extensions of induced posets of acyclic
orientations of $G$ equals $\chi(G) - 1$. -/
theorem isLeast_ascentCount_jordanHolder {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    IsLeast
      {a : ℕ | ∃ (ρ : G.AcyclicOrientation)
          (σ : Equiv.Perm (Fin (Fintype.card ρ.InducedPoset))),
        σ ∈ Order.jordanHolderSet ρ.InducedPoset (Order.naturalLabeling ρ.InducedPoset) ∧
          σ.ascentCount = a}
      (G.chromaticNumber.toNat - 1) := by
  have hg := isGreatest_descentCount_jordanHolder G
  have hle_card : G.chromaticNumber ≤ Fintype.card V := G.chromaticNumber_le_card
  have hξ_le : G.chromaticNumber.toNat ≤ Fintype.card V := ENat.toNat_le_of_le_natCast hle_card
  have hcol := G.colorable_chromaticNumber_of_fintype
  have hne_top : G.chromaticNumber ≠ ⊤ := (hle_card.trans_lt (ENat.natCast_lt_top _)).ne
  have hξ_pos : 0 < G.chromaticNumber.toNat :=
    Nat.cast_pos.mp ((ENat.natCast_toNat hne_top).symm ▸ hcol.chromaticNumber_pos)
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, σ, hmem, hdes⟩ := hg.1
    have hda := Equiv.Perm.descentCount_add_ascentCount σ
    have hc := Fintype.card_congr (SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex ρ)
    exact ⟨ρ, σ, hmem, by omega⟩
  · rintro a ⟨ρ, σ, hmem, hasc⟩
    have hda := Equiv.Perm.descentCount_add_ascentCount σ
    have hc := Fintype.card_congr (SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex ρ)
    have hle := hg.2 ⟨ρ, σ, hmem, rfl⟩; omega

/-- Gallai–Hasse–Roy–Vitaver chromatic number identity in terms of maximum descents of linear
extensions of induced posets (`Remark`). -/
theorem chromaticNumber_toNat_eq_card_sub_maxDescent {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {m : ℕ}
    (hm : IsGreatest
      {k : ℕ | ∃ (ρ : G.AcyclicOrientation)
          (σ : Equiv.Perm (Fin (Fintype.card ρ.InducedPoset))),
        σ ∈ Order.jordanHolderSet ρ.InducedPoset (Order.naturalLabeling ρ.InducedPoset) ∧
          σ.descentCount = k} m) :
    G.chromaticNumber.toNat = Fintype.card V - m := by
  have heq := hm.unique (isGreatest_descentCount_jordanHolder G)
  have hξ_le := ENat.toNat_le_of_le_natCast G.chromaticNumber_le_card; omega

/-- Gallai–Hasse–Roy–Vitaver chromatic number identity in terms of minimum ascents of linear
extensions of induced posets (`Remark`). -/
theorem chromaticNumber_toNat_eq_one_add_minAscent {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {a : ℕ}
    (ha : IsLeast
      {k : ℕ | ∃ (ρ : G.AcyclicOrientation)
          (σ : Equiv.Perm (Fin (Fintype.card ρ.InducedPoset))),
        σ ∈ Order.jordanHolderSet ρ.InducedPoset (Order.naturalLabeling ρ.InducedPoset) ∧
          σ.ascentCount = k} a) :
    G.chromaticNumber.toNat = 1 + a := by
  have heq := ha.unique (isLeast_ascentCount_jordanHolder G)
  have hcol := G.colorable_chromaticNumber_of_fintype
  have hne_top := (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
  have hξ_pos : 0 < G.chromaticNumber.toNat :=
    Nat.cast_pos.mp ((ENat.natCast_toNat hne_top).symm ▸ hcol.chromaticNumber_pos)
  omega

end GallaiHasseRoyVitaver

section TreeDistinguishingExample

/-- The $4$-vertex path $T_1 = P_4$ of length $3$. -/
def examplePath4 : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4

/-- Definitional unfolding of `examplePath4`. -/
theorem examplePath4_def : examplePath4 = SimpleGraph.pathGraph 4 := by unfold examplePath4; rfl

/-- The $4$-vertex star $T_2 = K_{1,3}$ with center $0$ and leaves $1, 2, 3$. -/
def exampleStar4 : SimpleGraph (Fin 4) := SimpleGraph.starGraph (0 : Fin 4)

/-- Definitional unfolding of `exampleStar4`. -/
theorem exampleStar4_def : exampleStar4 = SimpleGraph.starGraph (0 : Fin 4) := by
  unfold exampleStar4; rfl

/-- $T_1 = P_4$ is a tree. -/
theorem isTree_examplePath4 : examplePath4.IsTree := SimpleGraph.isTree_pathGraph_add_one 3

/-- $T_2 = K_{1,3}$ is a tree. -/
theorem isTree_exampleStar4 : exampleStar4.IsTree := SimpleGraph.isTree_starGraph (0 : Fin 4)

/-- The chromatic number of $T_1 = P_4$ is $2$. -/
theorem chromaticNumber_examplePath4 : examplePath4.chromaticNumber = 2 :=
  SimpleGraph.chromaticNumber_pathGraph 4 (by decide)

/-- The chromatic number of $T_2 = K_{1,3}$ is $2$. -/
theorem chromaticNumber_exampleStar4 : exampleStar4.chromaticNumber = 2 := by
  rw [show (2 : ℕ∞) = (1 : ℕ) + 1 by rfl,
    SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨⟨SimpleGraph.Coloring.mk (fun v ↦ if v = 0 then (0 : Fin 2) else 1) fun {u v} huv ↦ by
    rw [exampleStar4_def, SimpleGraph.starGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> simp_all⟩, fun ⟨c⟩ ↦ c.valid
      (by simp [exampleStar4_def, SimpleGraph.starGraph_adj] : exampleStar4.Adj 0 1)
      (Subsingleton.elim (c 0) (c 1))⟩

private lemma fin2_eq_one_sub_of_ne {a b : Fin 2} (h : a ≠ b) : b = 1 - a := by
  revert a b; decide

private def nextColor3 (x : Fin 3) (b : Bool) : Fin 3 := if b then x + 1 else x + 2

private def stepBool3 (x y : Fin 3) : Bool := decide (y = x + 1)

private lemma nextColor3_ne (x : Fin 3) (b : Bool) : nextColor3 x b ≠ x := by
  fin_cases x <;> cases b <;> decide

private lemma nextColor3_stepBool3 {x y : Fin 3} (h : x ≠ y) :
    nextColor3 x (stepBool3 x y) = y := by
  fin_cases x <;> fin_cases y <;> simp_all [nextColor3, stepBool3]

private lemma stepBool3_nextColor3 (x : Fin 3) (b : Bool) :
    stepBool3 x (nextColor3 x b) = b := by
  fin_cases x <;> cases b <;> decide

private lemma qChromaticOneCount_fin2_of_pat {d : ℕ} [NeZero d] (G : SimpleGraph (Fin d))
    (pat : Fin d → Bool) (hpat0 : pat 0 = true)
    (hvalid : ∀ (a : Fin 2) (u v : Fin d), G.Adj u v →
      (if pat u then a else 1 - a) ≠ (if pat v then a else 1 - a))
    (huniq : ∀ (c : G.Coloring (Fin 2)) (i : Fin d), c i = if pat i then c 0 else 1 - c 0)
    {R : Type*} [CommSemiring R] (q : R) :
    qChromaticOneCount G q 2 =
      ∑ a : Fin 2, q ^ (∑ v : Fin d, (((if pat v then a else 1 - a : Fin 2) : ℕ) + 1)) := by
  rw [qChromaticOneCount_def]
  let e : G.Coloring (Fin 2) ≃ Fin 2 :=
    { toFun := fun c ↦ c 0
      invFun := fun a ↦
        SimpleGraph.Coloring.mk (fun i ↦ if pat i then a else 1 - a) fun {u v} h ↦ hvalid a u v h
      left_inv := fun c ↦ DFunLike.ext _ _ fun i ↦ by
        change (if pat i then c 0 else 1 - c 0) = c i; exact (huniq c i).symm
      right_inv := fun a ↦ by change (if pat 0 then a else 1 - a) = a; simp [hpat0] }
  rw [← Fintype.sum_equiv e.symm
    (fun a ↦ q ^ (∑ v : Fin d, (((if pat v then a else 1 - a : Fin 2) : ℕ) + 1))) _
    fun _ ↦ by dsimp [e]; rfl]

private lemma betaPoly_sub_two_of_pat {d : ℕ} [NeZero d] (G : SimpleGraph (Fin d))
    (hχ : G.chromaticNumber = 2) (pat : Fin d → Bool) (hpat0 : pat 0 = true)
    (hvalid : ∀ (a : Fin 2) (u v : Fin d), G.Adj u v →
      (if pat u then a else 1 - a) ≠ (if pat v then a else 1 - a))
    (huniq : ∀ (c : G.Coloring (Fin 2)) (i : Fin d), c i = if pat i then c 0 else 1 - c 0) :
    betaPoly G (d - 2) =
      ∑ a : Fin 2, (Polynomial.X : ℕ[X]) ^
        (∑ v : Fin d, (((if pat v then a else 1 - a : Fin 2) : ℕ) + 1)) := by
  have hev := eval₂_betaPoly_sub_chromaticNumber G (Polynomial.X : ℕ[X])
  rw [hχ, Fintype.card_fin, eval₂_natCastRingHom_X, show (2 : ℕ∞).toNat = 2 from rfl,
    ← qChromaticOneCount_def, qChromaticOneCount_fin2_of_pat G pat hpat0 hvalid huniq] at hev
  exact hev

private lemma qChromaticOneCount_fin3_4 (G : SimpleGraph (Fin 4))
    (mkCol : Fin 3 × Bool × Bool × Bool → Fin 4 → Fin 3)
    (toFin : G.Coloring (Fin 3) → Fin 3 × Bool × Bool × Bool)
    (hvalid : ∀ p (u v : Fin 4), G.Adj u v → mkCol p u ≠ mkCol p v)
    (hleft : ∀ c i, mkCol (toFin c) i = c i)
    (hright : ∀ p, toFin (SimpleGraph.Coloring.mk (mkCol p) fun {u v} h ↦ hvalid p u v h) = p)
    {R : Type*} [CommSemiring R] (q : R) :
    qChromaticOneCount G q 3 =
      ∑ p : Fin 3 × Bool × Bool × Bool, q ^ (∑ v : Fin 4, ((mkCol p v : ℕ) + 1)) := by
  rw [qChromaticOneCount_def]
  let e : G.Coloring (Fin 3) ≃ Fin 3 × Bool × Bool × Bool :=
    { toFun := toFin
      invFun := fun p ↦ SimpleGraph.Coloring.mk (mkCol p) fun {u v} h ↦ hvalid p u v h
      left_inv := fun c ↦ DFunLike.ext _ _ (hleft c)
      right_inv := hright }
  rw [← Fintype.sum_equiv e.symm
    (fun p ↦ q ^ (∑ v : Fin 4, ((mkCol p v : ℕ) + 1))) _ fun _ ↦ by dsimp [e]; rfl]

/-- Exact $q$-chromatic count $\chi_{P_4}^{\mathbf{1}}(q, 2) = 2 q^6$ over any commutative
semiring. -/
theorem qChromaticOneCount_examplePath4_two {R : Type*} [CommSemiring R] (q : R) :
    qChromaticOneCount examplePath4 q 2 = 2 * q ^ 6 := by
  rw [qChromaticOneCount_fin2_of_pat examplePath4 (fun i ↦ decide (i.1 % 2 = 0)) rfl
    (fun a u v huv ↦ by
      rw [examplePath4_def, SimpleGraph.pathGraph_adj] at huv
      fin_cases a <;> fin_cases u <;> fin_cases v <;> simp_all)
    (fun c i ↦ by
      have hc1 : c 1 = 1 - c 0 := fin2_eq_one_sub_of_ne <|
        c.valid (by simp [examplePath4_def, SimpleGraph.pathGraph_adj] : examplePath4.Adj 0 1)
      have hc2 : c 2 = c 0 := by rw [fin2_eq_one_sub_of_ne (c.valid (by
        simp [examplePath4_def, SimpleGraph.pathGraph_adj] : examplePath4.Adj 1 2)),
        hc1, sub_sub_cancel]
      have hc3 : c 3 = 1 - c 0 := by rw [fin2_eq_one_sub_of_ne (c.valid (by
        simp [examplePath4_def, SimpleGraph.pathGraph_adj] : examplePath4.Adj 2 3)), hc2]
      fin_cases i <;> simp [hc1, hc2, hc3]), Fin.sum_univ_two,
    show ∑ v : Fin 4, (((if decide (v.1 % 2 = 0) then (0 : Fin 2) else 1 - 0 : Fin 2) : ℕ) + 1) =
      6 by decide,
    show ∑ v : Fin 4, (((if decide (v.1 % 2 = 0) then (1 : Fin 2) else 1 - 1 : Fin 2) : ℕ) + 1) =
      6 by decide, two_mul]

/-- Exact $q$-chromatic count $\chi_{K_{1,3}}^{\mathbf{1}}(q, 2) = q^7 + q^5$ over any
commutative semiring. -/
theorem qChromaticOneCount_exampleStar4_two {R : Type*} [CommSemiring R] (q : R) :
    qChromaticOneCount exampleStar4 q 2 = q ^ 7 + q ^ 5 := by
  rw [qChromaticOneCount_fin2_of_pat exampleStar4 (fun i ↦ decide (i = 0)) rfl
    (fun a u v huv ↦ by
      rw [exampleStar4_def, SimpleGraph.starGraph_adj] at huv
      fin_cases a <;> fin_cases u <;> fin_cases v <;> simp_all)
    (fun c i ↦ by
      have hc1 : c 1 = 1 - c 0 := fin2_eq_one_sub_of_ne <|
        c.valid (by simp [exampleStar4_def, SimpleGraph.starGraph_adj] : exampleStar4.Adj 0 1)
      have hc2 : c 2 = 1 - c 0 := fin2_eq_one_sub_of_ne <|
        c.valid (by simp [exampleStar4_def, SimpleGraph.starGraph_adj] : exampleStar4.Adj 0 2)
      have hc3 : c 3 = 1 - c 0 := fin2_eq_one_sub_of_ne <|
        c.valid (by simp [exampleStar4_def, SimpleGraph.starGraph_adj] : exampleStar4.Adj 0 3)
      fin_cases i <;> simp [hc1, hc2, hc3]), Fin.sum_univ_two,
    show ∑ v : Fin 4, (((if decide (v = 0) then (0 : Fin 2) else 1 - 0 : Fin 2) : ℕ) + 1) =
      7 by decide,
    show ∑ v : Fin 4, (((if decide (v = 0) then (1 : Fin 2) else 1 - 1 : Fin 2) : ℕ) + 1) =
      5 by decide]

/-- Exact $q$-chromatic count $\chi_{P_4}^{\mathbf{1}}(q, 3)$ over any commutative semiring. -/
theorem qChromaticOneCount_examplePath4_three {R : Type*} [CommSemiring R] (q : R) :
    qChromaticOneCount examplePath4 q 3 =
      2 * q ^ 6 + 6 * q ^ 7 + 8 * q ^ 8 + 6 * q ^ 9 + 2 * q ^ 10 := by
  let mkCol : Fin 3 × Bool × Bool × Bool → Fin 4 → Fin 3
    | ⟨a, _, _, _⟩, 0 => a
    | ⟨a, b1, _, _⟩, 1 => nextColor3 a b1
    | ⟨a, b1, b2, _⟩, 2 => nextColor3 (nextColor3 a b1) b2
    | ⟨a, b1, b2, b3⟩, 3 => nextColor3 (nextColor3 (nextColor3 a b1) b2) b3
  rw [qChromaticOneCount_fin3_4 examplePath4 mkCol
    (fun c ↦ (c 0, stepBool3 (c 0) (c 1), stepBool3 (c 1) (c 2), stepBool3 (c 2) (c 3)))
    (fun ⟨a, b1, b2, b3⟩ u v huv ↦ by
      rw [examplePath4_def, SimpleGraph.pathGraph_adj] at huv
      have h1 := nextColor3_ne a b1
      have h2 := nextColor3_ne (nextColor3 a b1) b2
      have h3 := nextColor3_ne (nextColor3 (nextColor3 a b1) b2) b3
      fin_cases u <;> fin_cases v <;> simp_all [mkCol, Ne.symm])
    (fun c i ↦ by
      have h01 := c.valid (by
        simp [examplePath4_def, SimpleGraph.pathGraph_adj] : examplePath4.Adj 0 1)
      have h12 := c.valid (by
        simp [examplePath4_def, SimpleGraph.pathGraph_adj] : examplePath4.Adj 1 2)
      have h23 := c.valid (by
        simp [examplePath4_def, SimpleGraph.pathGraph_adj] : examplePath4.Adj 2 3)
      fin_cases i
      · rfl
      · exact nextColor3_stepBool3 h01
      · change nextColor3 (nextColor3 (c 0) (stepBool3 (c 0) (c 1))) (stepBool3 (c 1) (c 2)) = c 2
        rw [nextColor3_stepBool3 h01, nextColor3_stepBool3 h12]
      · change nextColor3 (nextColor3 (nextColor3 (c 0) (stepBool3 (c 0) (c 1)))
          (stepBool3 (c 1) (c 2))) (stepBool3 (c 2) (c 3)) = c 3
        rw [nextColor3_stepBool3 h01, nextColor3_stepBool3 h12, nextColor3_stepBool3 h23])
    (fun ⟨a, b1, b2, b3⟩ ↦ Prod.ext rfl <| Prod.ext (stepBool3_nextColor3 a b1) <|
      Prod.ext (stepBool3_nextColor3 (nextColor3 a b1) b2)
        (stepBool3_nextColor3 (nextColor3 (nextColor3 a b1) b2) b3))]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Fin.sum_univ_four,
    mkCol, nextColor3]
  norm_num; ring

/-- Exact $q$-chromatic count $\chi_{K_{1,3}}^{\mathbf{1}}(q, 3)$ over any commutative semiring. -/
theorem qChromaticOneCount_exampleStar4_three {R : Type*} [CommSemiring R] (q : R) :
    qChromaticOneCount exampleStar4 q 3 =
      q ^ 5 + q ^ 6 + 7 * q ^ 7 + 6 * q ^ 8 + 7 * q ^ 9 + q ^ 10 + q ^ 11 := by
  let mkCol : Fin 3 × Bool × Bool × Bool → Fin 4 → Fin 3
    | ⟨a, _, _, _⟩, 0 => a
    | ⟨a, b1, _, _⟩, 1 => nextColor3 a b1
    | ⟨a, _, b2, _⟩, 2 => nextColor3 a b2
    | ⟨a, _, _, b3⟩, 3 => nextColor3 a b3
  rw [qChromaticOneCount_fin3_4 exampleStar4 mkCol
    (fun c ↦ (c 0, stepBool3 (c 0) (c 1), stepBool3 (c 0) (c 2), stepBool3 (c 0) (c 3)))
    (fun ⟨a, b1, b2, b3⟩ u v huv ↦ by
      rw [exampleStar4_def, SimpleGraph.starGraph_adj] at huv
      have h1 := nextColor3_ne a b1
      have h2 := nextColor3_ne a b2
      have h3 := nextColor3_ne a b3
      fin_cases u <;> fin_cases v <;> simp_all [mkCol, Ne.symm])
    (fun c i ↦ by
      have h01 := c.valid (by
        simp [exampleStar4_def, SimpleGraph.starGraph_adj] : exampleStar4.Adj 0 1)
      have h02 := c.valid (by
        simp [exampleStar4_def, SimpleGraph.starGraph_adj] : exampleStar4.Adj 0 2)
      have h03 := c.valid (by
        simp [exampleStar4_def, SimpleGraph.starGraph_adj] : exampleStar4.Adj 0 3)
      fin_cases i
      · rfl
      · exact nextColor3_stepBool3 h01
      · exact nextColor3_stepBool3 h02
      · exact nextColor3_stepBool3 h03)
    (fun ⟨a, b1, b2, b3⟩ ↦ Prod.ext rfl <| Prod.ext (stepBool3_nextColor3 a b1) <|
      Prod.ext (stepBool3_nextColor3 a b2) (stepBool3_nextColor3 a b3))]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Fin.sum_univ_four,
    mkCol, nextColor3]
  norm_num; ring

private lemma qBinom_five_four {R : Type*} [CommSemiring R] (q : R) :
    QAnalogue.qBinom q 5 4 = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
  rw [← QAnalogue.qBinom_sub_self q (n := 5) (k := 4) (by omega), show 5 - 4 = 1 by rfl,
    QAnalogue.qBinom_one_right, QAnalogue.qInt_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring

/-- $\beta_0(q) = 8 q^{10}$ for $T_1 = P_4$. -/
theorem betaPoly_examplePath4_zero : betaPoly examplePath4 0 = 8 * Polynomial.X ^ 10 := by
  have hch : Nat.choose (4 + 1) 2 = 10 := by decide
  have hsub : 4 - 1 = 3 := by decide
  rw [betaPoly_zero_of_isTree examplePath4 isTree_examplePath4, Fintype.card_fin, hch, hsub,
    nsmul_eq_mul]; norm_num

/-- $\beta_0(q) = 8 q^{10}$ for $T_2 = K_{1,3}$. -/
theorem betaPoly_exampleStar4_zero : betaPoly exampleStar4 0 = 8 * Polynomial.X ^ 10 := by
  have hch : Nat.choose (4 + 1) 2 = 10 := by decide
  have hsub : 4 - 1 = 3 := by decide
  rw [betaPoly_zero_of_isTree exampleStar4 isTree_exampleStar4, Fintype.card_fin, hch, hsub,
    nsmul_eq_mul]; norm_num

/-- $\beta_j(q) = 0$ for all $j \ge 3$ on $T_1 = P_4$. -/
theorem betaPoly_examplePath4_of_three_le {j : ℕ} (hj : 3 ≤ j) : betaPoly examplePath4 j = 0 :=
  betaPoly_eq_zero_of_sub_chromaticNumber_lt examplePath4
    (by rw [chromaticNumber_examplePath4]; simp; omega)

/-- $\beta_j(q) = 0$ for all $j \ge 3$ on $T_2 = K_{1,3}$. -/
theorem betaPoly_exampleStar4_of_three_le {j : ℕ} (hj : 3 ≤ j) : betaPoly exampleStar4 j = 0 :=
  betaPoly_eq_zero_of_sub_chromaticNumber_lt exampleStar4
    (by rw [chromaticNumber_exampleStar4]; simp; omega)

/-- $\beta_2(q) = 2 q^6$ for $T_1 = P_4$. -/
theorem betaPoly_examplePath4_two : betaPoly examplePath4 2 = 2 * Polynomial.X ^ 6 := by
  have hev := eval₂_betaPoly_sub_chromaticNumber examplePath4 (Polynomial.X : ℕ[X])
  rwa [chromaticNumber_examplePath4, Fintype.card_fin, eval₂_natCastRingHom_X,
    show (2 : ℕ∞).toNat = 2 from rfl, ← qChromaticOneCount_def,
    qChromaticOneCount_examplePath4_two] at hev

/-- $\beta_2(q) = q^7 + q^5$ for $T_2 = K_{1,3}$. -/
theorem betaPoly_exampleStar4_two :
    betaPoly exampleStar4 2 = Polynomial.X ^ 7 + Polynomial.X ^ 5 := by
  have hev := eval₂_betaPoly_sub_chromaticNumber exampleStar4 (Polynomial.X : ℕ[X])
  rwa [chromaticNumber_exampleStar4, Fintype.card_fin, eval₂_natCastRingHom_X,
    show (2 : ℕ∞).toNat = 2 from rfl, ← qChromaticOneCount_def,
    qChromaticOneCount_exampleStar4_two] at hev

private lemma betaPoly_fin4_one_aux (G : SimpleGraph (Fin 4))
    (h3 : betaPoly G 3 = 0) (h4 : betaPoly G 4 = 0) {p b2 rhs : ℕ[X]}
    (hp : qChromaticOneCount G (Polynomial.X : ℕ[X]) 3 = p) (hb2 : betaPoly G 2 = b2)
    (hid : p = rhs + b2 * (1 + Polynomial.X + Polynomial.X ^ 2 +
      Polynomial.X ^ 3 + Polynomial.X ^ 4)) :
    betaPoly G 1 = rhs := by
  have hexp := qChromaticOneCount_eq_sum_betaPoly G (Polynomial.X : ℕ[X]) 3
  rw [Fintype.card_fin, hp, hid, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hexp
  simp only [Nat.reduceAdd, eval₂_natCastRingHom_X,
    QAnalogue.qBinom_eq_zero_of_lt _ (by decide : 3 < 4), mul_zero, zero_mul, zero_add,
    QAnalogue.qBinom_self, mul_one, qBinom_five_four, h3, h4, hb2, add_zero] at hexp
  have hmap := congrArg (Polynomial.map (Nat.castRingHom ℤ)) hexp
  simp only [Polynomial.map_add] at hmap
  exact Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    (add_right_cancel hmap).symm

/-- $\beta_1(q) = 4 q^9 + 6 q^8 + 4 q^7$ for $T_1 = P_4$. -/
theorem betaPoly_examplePath4_one :
    betaPoly examplePath4 1 =
      4 * Polynomial.X ^ 9 + 6 * Polynomial.X ^ 8 + 4 * Polynomial.X ^ 7 :=
  betaPoly_fin4_one_aux examplePath4 (betaPoly_examplePath4_of_three_le (by decide))
    (betaPoly_examplePath4_of_three_le (by decide)) (qChromaticOneCount_examplePath4_three _)
    betaPoly_examplePath4_two (by ring)

/-- $\beta_1(q) = 5 q^9 + 4 q^8 + 5 q^7$ for $T_2 = K_{1,3}$. -/
theorem betaPoly_exampleStar4_one :
    betaPoly exampleStar4 1 =
      5 * Polynomial.X ^ 9 + 4 * Polynomial.X ^ 8 + 5 * Polynomial.X ^ 7 :=
  betaPoly_fin4_one_aux exampleStar4 (betaPoly_exampleStar4_of_three_le (by decide))
    (betaPoly_exampleStar4_of_three_le (by decide)) (qChromaticOneCount_exampleStar4_three _)
    betaPoly_exampleStar4_two (by ring)

private lemma qChromaticOneCount_fin4_eq_aux (G : SimpleGraph (Fin 4))
    (h3 : betaPoly G 3 = 0) (h4 : betaPoly G 4 = 0)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qChromaticOneCount G q n =
      (betaPoly G 0).eval₂ (Nat.castRingHom R) q * QAnalogue.qBinom q n 4 +
        (betaPoly G 1).eval₂ (Nat.castRingHom R) q * QAnalogue.qBinom q (n + 1) 4 +
        (betaPoly G 2).eval₂ (Nat.castRingHom R) q * QAnalogue.qBinom q (n + 2) 4 := by
  rw [qChromaticOneCount_eq_sum_betaPoly, Fintype.card_fin, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [h3, h4, Polynomial.eval₂_zero, zero_mul, add_zero]

/-- Full $q$-binomial expansion of $\chi_{P_4}^{\mathbf{1}}(q, n)$ over any commutative semiring. -/
theorem qChromaticOneCount_examplePath4_eq {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qChromaticOneCount examplePath4 q n =
      8 * q ^ 10 * QAnalogue.qBinom q n 4 +
        (4 * q ^ 9 + 6 * q ^ 8 + 4 * q ^ 7) * QAnalogue.qBinom q (n + 1) 4 +
        2 * q ^ 6 * QAnalogue.qBinom q (n + 2) 4 := by
  rw [qChromaticOneCount_fin4_eq_aux examplePath4 (betaPoly_examplePath4_of_three_le (by decide))
    (betaPoly_examplePath4_of_three_le (by decide)), betaPoly_examplePath4_zero,
    betaPoly_examplePath4_one, betaPoly_examplePath4_two]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_ofNat]

/-- Full $q$-binomial expansion of $\chi_{K_{1,3}}^{\mathbf{1}}(q, n)$ over any commutative
semiring. -/
theorem qChromaticOneCount_exampleStar4_eq {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qChromaticOneCount exampleStar4 q n =
      8 * q ^ 10 * QAnalogue.qBinom q n 4 +
        (5 * q ^ 9 + 4 * q ^ 8 + 5 * q ^ 7) * QAnalogue.qBinom q (n + 1) 4 +
        (q ^ 7 + q ^ 5) * QAnalogue.qBinom q (n + 2) 4 := by
  rw [qChromaticOneCount_fin4_eq_aux exampleStar4 (betaPoly_exampleStar4_of_three_le (by decide))
    (betaPoly_exampleStar4_of_three_le (by decide)), betaPoly_exampleStar4_zero,
    betaPoly_exampleStar4_one, betaPoly_exampleStar4_two]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_ofNat]

/-- $\beta_2(q)$ distinguishes the two $4$-vertex trees $T_1 = P_4$ and $T_2 = K_{1,3}$. -/
theorem betaPoly_examplePath4_ne_exampleStar4 :
    betaPoly examplePath4 2 ≠ betaPoly exampleStar4 2 := by
  rw [betaPoly_examplePath4_two, betaPoly_exampleStar4_two]
  intro h; have h5 := congrArg (fun p : ℕ[X] ↦ p.coeff 5) h; simp at h5

/-- The $5$-vertex path $P_5$ of length $4$. -/
def examplePath5 : SimpleGraph (Fin 5) := SimpleGraph.pathGraph 5

/-- Definitional unfolding of `examplePath5`. -/
theorem examplePath5_def : examplePath5 = SimpleGraph.pathGraph 5 := by unfold examplePath5; rfl

/-- The $5$-vertex fork ($Y$-tree) with edges $\{0,1\}$, $\{1,2\}$, $\{2,3\}$, and $\{2,4\}$. -/
def exampleFork5 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v : Fin 5 ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 4)

/-- Definitional unfolding of `exampleFork5`. -/
theorem exampleFork5_def :
    exampleFork5 = SimpleGraph.fromRel fun u v : Fin 5 ↦
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 4) := by
  unfold exampleFork5; rfl

/-- $P_5$ is a tree. -/
theorem isTree_examplePath5 : examplePath5.IsTree := SimpleGraph.isTree_pathGraph_add_one 4

/-- The $5$-vertex fork tree is a tree. -/
theorem isTree_exampleFork5 : exampleFork5.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hadj : ∀ u v : Fin 5, exampleFork5.Adj u v ↔
      u ≠ v ∧ ((u = 0 ∧ v = 1) ∨ (v = 0 ∧ u = 1) ∨ (u = 1 ∧ v = 2) ∨ (v = 1 ∧ u = 2) ∨
        (u = 2 ∧ v = 3) ∨ (v = 2 ∧ u = 3) ∨ (u = 2 ∧ v = 4) ∨ (v = 2 ∧ u = 4)) := by
    intro u v; rw [exampleFork5_def, SimpleGraph.fromRel_adj]; tauto
  have h2 : ∀ v : Fin 5, exampleFork5.Reachable 2 v := fun v ↦ by
    fin_cases v
    · exact ((hadj 2 1).mpr (by decide)).reachable.trans ((hadj 1 0).mpr (by decide)).reachable
    · exact ((hadj 2 1).mpr (by decide)).reachable
    · exact SimpleGraph.Reachable.refl 2
    · exact ((hadj 2 3).mpr (by decide)).reachable
    · exact ((hadj 2 4).mpr (by decide)).reachable
  refine ⟨SimpleGraph.Connected.mk fun u v ↦ (h2 u).symm.trans (h2 v), ?_⟩
  have hedge : exampleFork5.edgeSet =
      (({s(0, 1), s(1, 2), s(2, 3), s(2, 4)} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5))) := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, hadj, SetLike.mem_coe]; fin_cases u <;> fin_cases v <;> decide
  rw [hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
    Fintype.card_fin]; decide

/-- The chromatic number of $P_5$ is $2$. -/
theorem chromaticNumber_examplePath5 : examplePath5.chromaticNumber = 2 :=
  SimpleGraph.chromaticNumber_pathGraph 5 (by decide)

/-- The chromatic number of the $5$-vertex fork tree is $2$. -/
theorem chromaticNumber_exampleFork5 : exampleFork5.chromaticNumber = 2 := by
  rw [show (2 : ℕ∞) = (1 : ℕ) + 1 by rfl,
    SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨⟨SimpleGraph.Coloring.mk (fun v ↦ if v = 0 ∨ v = 2 then (0 : Fin 2) else 1)
    fun {u v} huv ↦ by
      rw [exampleFork5_def, SimpleGraph.fromRel_adj] at huv
      fin_cases u <;> fin_cases v <;> simp_all⟩, fun ⟨c⟩ ↦ c.valid
    (by simp [exampleFork5_def, SimpleGraph.fromRel_adj] : exampleFork5.Adj 0 1)
    (Subsingleton.elim (c 0) (c 1))⟩

/-- $P_5$ and the $5$-vertex fork tree are non-isomorphic. -/
theorem isEmpty_iso_examplePath5_exampleFork5 : IsEmpty (examplePath5 ≃g exampleFork5) := by
  refine ⟨fun φ ↦ ?_⟩
  have hadj (v : Fin 5) (h : exampleFork5.Adj 2 v) :
      (SimpleGraph.pathGraph 5).Adj (φ.symm 2) (φ.symm v) := by
    rw [← examplePath5_def]; exact φ.symm.map_adj_iff.mpr h
  have hnod : ∀ u a b c : Fin 5, ¬ ((SimpleGraph.pathGraph 5).Adj u a ∧
      (SimpleGraph.pathGraph 5).Adj u b ∧ (SimpleGraph.pathGraph 5).Adj u c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c) := by decide
  exact hnod (φ.symm 2) (φ.symm 1) (φ.symm 3) (φ.symm 4)
    ⟨hadj 1 (by rw [exampleFork5_def, SimpleGraph.fromRel_adj]; decide),
     hadj 3 (by rw [exampleFork5_def, SimpleGraph.fromRel_adj]; decide),
     hadj 4 (by rw [exampleFork5_def, SimpleGraph.fromRel_adj]; decide),
     φ.symm.injective.ne (by decide), φ.symm.injective.ne (by decide),
     φ.symm.injective.ne (by decide)⟩

/-- Both $P_5$ and the $5$-vertex fork tree have $\beta_3(q) = q^7 + q^8$, so $\beta_{d - 2}(q)$
does not distinguish all non-isomorphic trees on $d = 5$ vertices. -/
theorem betaPoly_examplePath5_three_eq_exampleFork5 :
    betaPoly examplePath5 3 = betaPoly exampleFork5 3 := by
  have hp5 : examplePath5.Adj 0 1 ∧ examplePath5.Adj 1 2 ∧
      examplePath5.Adj 2 3 ∧ examplePath5.Adj 3 4 := by
    simp [examplePath5_def, SimpleGraph.pathGraph_adj]
  have hf5 : exampleFork5.Adj 0 1 ∧ exampleFork5.Adj 1 2 ∧
      exampleFork5.Adj 2 3 ∧ exampleFork5.Adj 2 4 := by
    simp [exampleFork5_def, SimpleGraph.fromRel_adj]
  have hp : betaPoly examplePath5 3 = Polynomial.X ^ 7 + Polynomial.X ^ 8 := by
    rw [show (3 : ℕ) = 5 - 2 from rfl,
      betaPoly_sub_two_of_pat examplePath5 chromaticNumber_examplePath5
        (fun i ↦ decide (i.1 % 2 = 0)) rfl
        (fun a u v huv ↦ by
          rw [examplePath5_def, SimpleGraph.pathGraph_adj] at huv
          fin_cases a <;> fin_cases u <;> fin_cases v <;> simp_all)
        (fun c i ↦ by
          have h01 := fin2_eq_one_sub_of_ne (c.valid hp5.1)
          have h12 : c 2 = c 0 := by
            rw [fin2_eq_one_sub_of_ne (c.valid hp5.2.1), h01, sub_sub_cancel]
          have h23 : c 3 = 1 - c 0 := by rw [fin2_eq_one_sub_of_ne (c.valid hp5.2.2.1), h12]
          have h34 : c 4 = c 0 := by
            rw [fin2_eq_one_sub_of_ne (c.valid hp5.2.2.2), h23, sub_sub_cancel]
          fin_cases i <;> simp [h01, h12, h23, h34]), Fin.sum_univ_two,
      show ∑ v : Fin 5, (((if decide (v.1 % 2 = 0) then (0 : Fin 2)
        else 1 - 0 : Fin 2) : ℕ) + 1) = 7 by decide,
      show ∑ v : Fin 5, (((if decide (v.1 % 2 = 0) then (1 : Fin 2)
        else 1 - 1 : Fin 2) : ℕ) + 1) = 8 by decide]
  have hf : betaPoly exampleFork5 3 = Polynomial.X ^ 7 + Polynomial.X ^ 8 := by
    rw [show (3 : ℕ) = 5 - 2 from rfl,
      betaPoly_sub_two_of_pat exampleFork5 chromaticNumber_exampleFork5
        (fun i ↦ decide (i = 0 ∨ i = 2)) rfl
        (fun a u v huv ↦ by
          rw [exampleFork5_def, SimpleGraph.fromRel_adj] at huv
          fin_cases a <;> fin_cases u <;> fin_cases v <;> simp_all)
        (fun c i ↦ by
          have h01 := fin2_eq_one_sub_of_ne (c.valid hf5.1)
          have h12 : c 2 = c 0 := by
            rw [fin2_eq_one_sub_of_ne (c.valid hf5.2.1), h01, sub_sub_cancel]
          have h23 : c 3 = 1 - c 0 := by rw [fin2_eq_one_sub_of_ne (c.valid hf5.2.2.1), h12]
          have h24 : c 4 = 1 - c 0 := by rw [fin2_eq_one_sub_of_ne (c.valid hf5.2.2.2), h12]
          fin_cases i <;> simp [h01, h12, h23, h24]), Fin.sum_univ_two,
      show ∑ v : Fin 5, (((if decide (v = 0 ∨ v = 2) then (0 : Fin 2)
        else 1 - 0 : Fin 2) : ℕ) + 1) = 8 by decide,
      show ∑ v : Fin 5, (((if decide (v = 0 ∨ v = 2) then (1 : Fin 2)
        else 1 - 1 : Fin 2) : ℕ) + 1) = 7 by decide, add_comm]
  rw [hp, hf]

end TreeDistinguishingExample

end Papers.arxiv_2403_19573
