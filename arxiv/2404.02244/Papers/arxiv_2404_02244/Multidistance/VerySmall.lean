module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Ben Green, Freddie Manners,
   Terence Tao, "Marton's Conjecture in abelian groups with bounded torsion", arXiv:2404.02244,
   https://arxiv.org/abs/2404.02244v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02244.Multidistance.CollisionEnergy
public import Papers.arxiv_2404_02244.Multidistance.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Small-Multidistance Subgroup Approximation

Elementary collision-energy and Freiman $\frac{3}{2}$ proof of the small-distance subgroup
approximation theorem (`[Theorem 1.3]{gmt}`, Green--Manners--Tao, *Sumsets and entropy
revisited*) and its multidistance consequence `Proposition \label{multi-vsmall}`. All
declarations are proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2404_02244.exists_subgroup_ruzsaDist_le_of_lt`: if
  $\mathrm{d}[p; -q] < 10^{-10}$, there is a finite subgroup $H \le G$ with
  $\mathrm{d}[p; U_H] \le 8 \cdot 10^8\,\mathrm{d}[p; -q]$ and $H \subseteq 6S$ whenever
  $0 \in S = -S$ contains $\mathrm{supp}(p) \cup \mathrm{supp}(q)$.
- `Papers.arxiv_2404_02244.multi_vsmall` (`Proposition \label{multi-vsmall}`): if
  $\mathrm{D}[X_I] < 10^{-10}$ for an indexing set $I$ of size $m \ge 2$, there is a finite
  subgroup $H \le G$ with
  $\sum_{i \in I} \mathrm{d}[X_i; U_H] \le (8 \cdot 10^8 + 1) m\,\mathrm{D}[X_I]$
  and $H \subseteq 6S$.

## Source correspondence
- `main.tex`: `Proposition \label{multi-vsmall}`,
  citing `[Theorem 1.3]{gmt}`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Pointwise
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2404_02244

section FreimanSubgroup

variable {G : Type*} [AddCommGroup G]

/-- **Freiman's $\frac{3}{2}$ lemma**: if $0 \in A = -A \subseteq G$ is finite and
$2 |A + A| < 3 |A|$, then $A + A$ is a finite additive subgroup of $G$. -/
private lemma freiman_three_halves_subgroup [DecidableEq G] {A : Finset G} (h0 : (0 : G) ∈ A)
    (hneg : ∀ a ∈ A, -a ∈ A) (hcard : 2 * (A + A).card < 3 * A.card) :
    ∃ (H : AddSubgroup G) (_ : Finite H), (H : Set G) = ((A + A : Finset G) : Set G) := by
  classical
  have hinter_large : ∀ z ∈ A + A, A.card < 2 * (A ∩ A.image (z + ·)).card := by
    intro z hz; obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    let S₁ := A.image (a + ·); let S₂ := A.image ((-b) + ·)
    have hS₁ : S₁.card = A.card := Finset.card_image_of_injective A fun _ _ h ↦ add_left_cancel h
    have hS₂ : S₂.card = A.card := Finset.card_image_of_injective A fun _ _ h ↦ add_left_cancel h
    have hunion_sub : S₁ ∪ S₂ ⊆ A + A := by
      intro x hx; rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1; exact Finset.add_mem_add ha hy
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2; exact Finset.add_mem_add (hneg b hb) hy
    have hcu := Finset.card_union_add_card_inter S₁ S₂; have hle := Finset.card_le_card hunion_sub
    have hmap_sub : (S₁ ∩ S₂).image (· + b) ⊆ A ∩ A.image ((a + b) + ·) := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨a₂, ha₂, ha₂_eq⟩ := Finset.mem_image.mp hx2
      have heq2 : (a + a₁) + b = a₂ := by rw [← ha₂_eq]; abel
      exact Finset.mem_inter.mpr ⟨heq2 ▸ ha₂, Finset.mem_image.mpr ⟨a₁, ha₁, by abel⟩⟩
    have hinj_b : Set.InjOn (· + b) ((S₁ ∩ S₂ : Finset G) : Set G) :=
      fun _ _ _ _ h ↦ add_right_cancel h
    have hcard_map : (S₁ ∩ S₂).card ≤ (A ∩ A.image ((a + b) + ·)).card := by
      rw [← Finset.card_image_of_injOn hinj_b]; exact Finset.card_le_card hmap_sub
    omega
  have hsub_closed : ∀ z₁ ∈ A + A, ∀ z₂ ∈ A + A, z₁ - z₂ ∈ A + A := by
    intro z₁ hz₁ z₂ hz₂
    let I₁ := A ∩ A.image (z₁ + ·); let I₂ := A ∩ A.image (z₂ + ·)
    have h1 : A.card < 2 * I₁.card := hinter_large z₁ hz₁
    have h2 : A.card < 2 * I₂.card := hinter_large z₂ hz₂
    have hunion : (I₁ ∪ I₂).card ≤ A.card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    have hcu := Finset.card_union_add_card_inter I₁ I₂
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (I₁ ∩ I₂).card)
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    obtain ⟨a₁, ha₁, hxa₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx1).2
    obtain ⟨a₂, ha₂, hxa₂⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx2).2
    have hdiff : z₁ - z₂ = a₂ + (-a₁) := by
      have heq : z₁ + a₁ = z₂ + a₂ := hxa₁.trans hxa₂.symm
      calc z₁ - z₂ = (z₁ + a₁) - z₂ - a₁ := by abel
        _ = (z₂ + a₂) - z₂ - a₁ := by rw [heq]
        _ = a₂ + (-a₁) := by abel
    rw [hdiff]; exact Finset.add_mem_add ha₂ (hneg a₁ ha₁)
  have h0_AA : (0 : G) ∈ A + A := by rw [← add_zero (0 : G)]; exact Finset.add_mem_add h0 h0
  exact ⟨{ carrier := ((A + A : Finset G) : Set G), zero_mem' := h0_AA
           add_mem' := fun {x y} hx hy ↦ by
             have hny : -y ∈ A + A := by have := hsub_closed 0 h0_AA y hy; rwa [zero_sub] at this
             have := hsub_closed x hx (-y) hny; rwa [sub_neg_eq_add] at this
           neg_mem' := fun {x} hx ↦ by have := hsub_closed 0 h0_AA x hx; rwa [zero_sub] at this },
    Set.Finite.to_subtype (A + A).finite_toSet, rfl⟩

private lemma uniformSubgroupPMF_apply_eq
    (H : AddSubgroup G) [Finite H] [DecidablePred (· ∈ H)] (u : G) :
    (uniformSubgroupPMF H) u = if u ∈ H then (Nat.card H : ℝ≥0∞)⁻¹ else 0 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H; have _ : Nonempty H := ⟨0⟩
  rw [uniformSubgroupPMF_def]
  simp only [PMF.map_apply, PMF.uniformFintype_apply, tsum_fintype]
  by_cases hu : u ∈ H
  · let hu' : H := ⟨u, hu⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h, Finset.sum_eq_single hu']
    · simp [hu']
    · intro h _ hne; exact ite_eq_right_iff.mpr fun h1 ↦ absurd (Subtype.ext h1.symm) hne
    · intro habs; exact absurd (Finset.mem_univ hu') habs
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
    refine Finset.sum_eq_zero fun h _ ↦ ite_eq_right_iff.mpr fun h1 ↦ absurd (h1 ▸ h.2) hu

/-- Quotient coset decomposition of entropy:
$\mathbf{H}[p + U_H] = \log |H| + \mathbf{H}[\pi(p)]$. -/
private lemma entropyPMF_add_uniformSubgroupPMF (H : AddSubgroup G) [Finite H]
    {p : PMF G} (hp : IsFinSupp p) :
    entropyPMF ((p.prod (uniformSubgroupPMF H)).map fun x ↦ x.1 + x.2) =
      Real.log (Nat.card H) + entropyPMF (p.map (QuotientAddGroup.mk' H)) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H; have _ : Nonempty H := ⟨0⟩
  let π := QuotientAddGroup.mk' H; let Z : PMF (G ⧸ H) := p.map π
  let pH : PMF G := (p.prod (uniformSubgroupPMF H)).map fun x ↦ x.1 + x.2
  have hZ : IsFinSupp Z := hp.map π
  have hcard_pos : (0 : ℝ) < Nat.card H := by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hpH_apply : ∀ y : G, (pH y).toReal = (Z (π y)).toReal / (Nat.card H : ℝ) := fun y ↦ by
    have hpmf : pH y = Z (π y) * (Nat.card H : ℝ≥0∞)⁻¹ := by
      simp only [pH, Z, PMF.map_apply, PMF.prod_apply]; rw [tsum_prod', ← ENNReal.tsum_mul_right]
      refine tsum_congr fun x ↦ ?_
      rw [tsum_eq_single (y - x) (fun u hu ↦ by
          dsimp only; exact ite_eq_right_iff.mpr fun h ↦ absurd (eq_sub_of_add_eq' h.symm) hu),
        uniformSubgroupPMF_apply_eq H]
      dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd (add_sub_cancel x y).symm h]
      have hiff : (π y = π x) ↔ (y - x ∈ H) := by
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq, neg_add_eq_sub, sub_mem_comm_iff]
      by_cases h1 : y - x ∈ H
      · simp [h1, hiff.mpr h1]
      · simp [h1, show π y ≠ π x from fun h2 ↦ h1 (hiff.mp h2)]
    rw [hpmf, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
  let Hfin : Finset G := Finset.univ.image (Subtype.val : H → G)
  have hHfin_card : Hfin.card = Nat.card H := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
      Nat.card_eq_fintype_card]
  have hHfin_mem : ∀ h : G, h ∈ Hfin ↔ h ∈ H := fun h ↦ by
    simp only [Hfin, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hh ↦ ⟨⟨h, hh⟩, rfl⟩⟩
  let rep : G ⧸ H → G := fun c ↦ Quotient.out c
  have hrep_pi : ∀ c : G ⧸ H, π (rep c) = c := fun c ↦ Quotient.out_eq' c
  let emb : (G ⧸ H) × G → G := fun p ↦ rep p.1 + p.2
  have hemb_inj :
      Set.InjOn emb ((hZ.toFinset ×ˢ Hfin : Finset ((G ⧸ H) × G)) : Set ((G ⧸ H) × G)) := by
    rintro ⟨c₁, h₁⟩ hc₁h₁ ⟨c₂, h₂⟩ hc₂h₂ heq; dsimp only [emb] at heq
    have hh₁ : h₁ ∈ H := (hHfin_mem h₁).mp (Finset.mem_product.mp hc₁h₁).2
    have hh₂ : h₂ ∈ H := (hHfin_mem h₂).mp (Finset.mem_product.mp hc₂h₂).2
    have hc_eq : c₁ = c₂ := by
      have h1 := congrArg π heq
      rw [map_add, map_add, hrep_pi, hrep_pi, QuotientAddGroup.mk'_apply,
        (QuotientAddGroup.eq_zero_iff h₁).mpr hh₁, QuotientAddGroup.mk'_apply,
        (QuotientAddGroup.eq_zero_iff h₂).mpr hh₂, add_zero, add_zero] at h1; exact h1
    subst hc_eq; exact Prod.ext rfl (add_left_cancel heq)
  have hsupp_sub : pH.support ⊆ (((hZ.toFinset ×ˢ Hfin).image emb : Finset G) : Set G) := by
    intro y hy; rw [Finset.coe_image, Set.mem_image]
    have hy_pos : 0 < (pH y).toReal :=
      ENNReal.toReal_pos ((pH.mem_support_iff y).mp hy) (pH.apply_ne_top y)
    rw [hpH_apply] at hy_pos
    have hZ_pos : 0 < (Z (π y)).toReal := (div_pos_iff_of_pos_right hcard_pos).mp hy_pos
    have hZ_mem : π y ∈ hZ.toFinset := hZ.mem_toFinset.mpr ((Z.mem_support_iff _).mpr fun h0 ↦ by
      rw [h0, ENNReal.toReal_zero] at hZ_pos; exact lt_irrefl 0 hZ_pos)
    have hdiff_H : y - rep (π y) ∈ H := by
      rw [← QuotientAddGroup.eq_zero_iff, ← QuotientAddGroup.mk'_apply, map_sub, hrep_pi, sub_self]
    exact ⟨(π y, y - rep (π y)), Finset.mem_product.mpr ⟨hZ_mem, (hHfin_mem _).mpr hdiff_H⟩,
      add_sub_cancel (rep (π y)) y⟩
  rw [entropyPMF_eq_sum_of_subset hsupp_sub, Finset.sum_image hemb_inj, Finset.sum_product]
  have hinner : ∀ c ∈ hZ.toFinset,
      ∑ h ∈ Hfin, Real.negMulLog (pH (emb (c, h))).toReal =
        Real.negMulLog (Z c).toReal + (Z c).toReal * Real.log (Nat.card H) := fun c hc ↦ by
    have hc_pos : 0 < (Z c).toReal :=
      ENNReal.toReal_pos ((Z.mem_support_iff c).mp (hZ.mem_toFinset.mp hc)) (Z.apply_ne_top c)
    have hconst : ∀ h ∈ Hfin,
        Real.negMulLog (pH (emb (c, h))).toReal =
          Real.negMulLog ((Z c).toReal / (Nat.card H : ℝ)) := fun h hh ↦ by
      rw [hpH_apply]; dsimp only [emb]; rw [map_add, hrep_pi, QuotientAddGroup.mk'_apply,
        (QuotientAddGroup.eq_zero_iff h).mpr ((hHfin_mem h).mp hh), add_zero]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hHfin_card, nsmul_eq_mul]
    simp only [Real.negMulLog]; rw [Real.log_div hc_pos.ne' hcard_pos.ne']; field_simp; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_toReal_toFinset hZ, one_mul, add_comm, entropyPMF_eq_sum hZ]

/-- Quotient contraction for self-distance: $\mathrm{d}[\pi(p); -\pi(p)] \le \mathrm{d}[p; -p]$. -/
private lemma ruzsaDistPMF_quotient_neg_self_le (H : AddSubgroup G) {p : PMF G} (hp : IsFinSupp p) :
    ruzsaDistPMF (p.map (QuotientAddGroup.mk' H))
        ((p.map (QuotientAddGroup.mk' H)).map Neg.neg) ≤ ruzsaDistPMF p (p.map Neg.neg) := by
  classical
  let π := QuotientAddGroup.mk' H; let Z := p.map π; let Q := p.prod p
  have hQ : IsFinSupp Q := hp.prod hp
  have hind : AreIndepRV Q Prod.fst Prod.snd := by
    rw [areIndepRV_def, map_fst_prod_pmf, map_snd_prod_pmf]; exact PMF.map_id Q
  have hX1 : Q.map Prod.fst = p := map_fst_prod_pmf p p
  have hX2 : Q.map Prod.snd = p := map_snd_prod_pmf p p
  have hZ_diff_ent : ruzsaDistPMF Z (Z.map Neg.neg) =
      entropyRV Q (fun u ↦ π (u.1 - u.2)) - entropyRV Q (fun u ↦ π u.1) := by
    have hmapZ : Q.map (fun u ↦ π u.1) = Z := by
      have : (fun u : G × G ↦ π u.1) = π ∘ Prod.fst := rfl; rw [this, ← PMF.map_comp, hX1]
    have hmapZdiff : Q.map (fun u ↦ π (u.1 - u.2)) = (Z.prod Z).map fun v ↦ v.1 - v.2 := by
      have h1 : (fun u : G × G ↦ π (u.1 - u.2)) =
          (fun v : (G ⧸ H) × (G ⧸ H) ↦ v.1 - v.2) ∘ (fun u ↦ (π u.1, π u.2)) := by
        ext u; simp [map_sub]
      have h2 : Q.map (fun u : G × G ↦ (π u.1, π u.2)) = Z.prod Z := by
        have hcomp := (areIndepRV_def _ _ _).mp (hind.comp π π)
        rw [← PMF.map_comp, ← PMF.map_comp, hX1, hX2] at hcomp; exact hcomp
      rw [h1, ← PMF.map_comp, h2]
    have hdZ := entropyPMF_diffPMF_sub_eq Z
    rw [diffPMF_def] at hdZ; rw [entropyRV_def, entropyRV_def, hmapZ, hmapZdiff, hdZ]
  have hp_diff_ent : ruzsaDistPMF p (p.map Neg.neg) =
      entropyRV Q (fun u ↦ u.1 - u.2) - entropyRV Q Prod.fst := by
    have hd := entropyPMF_diffPMF_sub_eq p
    rw [diffPMF_def] at hd; rw [entropyRV_def, entropyRV_def, hX1, hd]
  have hcond1 : condEntropyRV Q (fun u ↦ u.1 - u.2) (fun u ↦ π (u.1 - u.2)) =
      entropyRV Q (fun u ↦ u.1 - u.2) - entropyRV Q (fun u ↦ π (u.1 - u.2)) := by
    rw [condEntropyRV_def]
    have hinj : entropyRV Q (fun u ↦ (u.1 - u.2, π (u.1 - u.2))) =
        entropyRV Q (fun u ↦ u.1 - u.2) := by
      have : (fun u : G × G ↦ (u.1 - u.2, π (u.1 - u.2))) =
          (fun d : G ↦ (d, π d)) ∘ (fun u ↦ u.1 - u.2) := rfl
      rw [this]; exact entropyRV_comp_of_injOn Q hQ (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
    rw [hinj]
  have hcond2 : condEntropyRV Q (fun u ↦ u.1 - u.2) (fun u ↦ (π u.1, u.2)) ≤
      condEntropyRV Q (fun u ↦ u.1 - u.2) (fun u ↦ π (u.1 - u.2)) := by
    have hcomp : (fun u : G × G ↦ π (u.1 - u.2)) =
        (fun w : (G ⧸ H) × G ↦ w.1 - π w.2) ∘ (fun u ↦ (π u.1, u.2)) := by ext u; simp [map_sub]
    rw [hcomp]; exact condEntropyRV_le_comp_right_of_isFinSupp hQ _ _ _
  have hcond3 : condEntropyRV Q (fun u ↦ u.1 - u.2) (fun u ↦ (π u.1, u.2)) =
      entropyRV Q Prod.fst - entropyRV Q (fun u ↦ π u.1) := by
    rw [condEntropyRV_def]
    have hinj1 : entropyRV Q (fun u ↦ (u.1 - u.2, (π u.1, u.2))) =
        entropyRV Q (fun u ↦ (u.1, (π u.1, u.2))) := by
      have h1 : (fun u : G × G ↦ (u.1 - u.2, (π u.1, u.2))) =
          (fun t : G × (G ⧸ H) × G ↦ (t.1 - t.2.2, t.2)) ∘ (fun u ↦ (u.1, (π u.1, u.2))) := rfl
      rw [h1]; exact entropyRV_comp_of_injOn Q hQ fun a _ b _ h ↦ by
        have h2 : a.2 = b.2 := (Prod.mk.inj h).2
        have h1' : a.1 - a.2.2 = b.1 - b.2.2 := (Prod.mk.inj h).1
        exact Prod.ext (sub_left_inj.mp (h2 ▸ h1')) h2
    have hprod1 : entropyRV Q (fun u ↦ (u.1, (π u.1, u.2))) =
        entropyRV Q Prod.fst + entropyRV Q Prod.snd := by
      have hassoc : entropyRV Q (fun u ↦ (u.1, (π u.1, u.2))) =
          entropyRV Q (fun u ↦ ((u.1, π u.1), u.2)) := by
        have : (fun u : G × G ↦ (u.1, (π u.1, u.2))) =
            (Equiv.prodAssoc G (G ⧸ H) G) ∘ (fun u ↦ ((u.1, π u.1), u.2)) := rfl
        rw [this]; exact entropyRV_comp_of_injOn Q hQ (Equiv.injective _).injOn
      have hinj_fst : entropyRV Q (fun u ↦ (u.1, π u.1)) = entropyRV Q Prod.fst := by
        have : (fun u : G × G ↦ (u.1, π u.1)) = (fun x : G ↦ (x, π x)) ∘ Prod.fst := rfl
        rw [this]; exact entropyRV_comp_of_injOn Q hQ (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
      have hp1 : entropyRV Q (fun u ↦ ((u.1, π u.1), u.2)) =
          entropyRV Q (fun u ↦ (u.1, π u.1)) + entropyRV Q Prod.snd :=
        (hind.comp (fun x ↦ (x, π x)) id).entropyRV_prod hQ
      rw [hassoc, hp1, hinj_fst]
    have hprod2 : entropyRV Q (fun u ↦ (π u.1, u.2)) =
        entropyRV Q (fun u ↦ π u.1) + entropyRV Q Prod.snd := (hind.comp π id).entropyRV_prod hQ
    rw [hinj1, hprod1, hprod2]; ring
  rw [hZ_diff_ent, hp_diff_ent]; linarith only [hcond1, hcond2, hcond3]

end FreimanSubgroup

section SmallDistanceSubgroup

variable {G : Type*} [AddCommGroup G]

private lemma psi_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ t - 1 - Real.log t := by
  linarith only [Real.log_le_sub_one_of_pos ht]

/-- Elementary splitting bound for `Real.negMulLog (a + r)`. -/
private lemma negMulLog_sub_le {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hu : 0 < a + r) :
    Real.negMulLog a ≤ Real.negMulLog (a + r) - r * (-Real.log (a + r)) + r := by
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · simp only [← ha0, zero_add, Real.negMulLog]; linarith only [hr]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hu ha_pos)
    rw [Real.log_div hu.ne' ha_pos.ne'] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog ha_pos.le
    have hm2 : a * (Real.log (a + r) - Real.log a) ≤ r := by
      have ha' := ha_pos.ne'
      have hmul : a * ((a + r) / a - 1) = r := by field_simp; ring
      linarith only [hm, hmul]
    simp only [Real.negMulLog]
    have hring : -a * Real.log a = -(a + r) * Real.log (a + r) -
        r * (-Real.log (a + r)) + a * (Real.log (a + r) - Real.log a) := by ring
    linarith only [hm2, hring]

/-- Typical-level-set truncation: when $\mathrm{d}[p; -p] < 10^{-4}$, restricting $p$ to
points with symmetric $\psi$-divergence $\le 1/6$ from a good basepoint $x_0$ yields a finitely
supported distribution $p'$ supported inside $\mathrm{supp}(p)$, within Ruzsa distance
$\le 134\,\mathrm{d}[p; -p]$, and having no spikes: $(1/17) E_0(p') \le p'(x) \le 17 E_0(p')$
on $\mathrm{supp}(p')$. -/
private lemma exists_no_spike_truncation {p : PMF G} (hp : IsFinSupp p)
    (hd : ruzsaDistPMF p (p.map Neg.neg) < 1 / 10000) :
    ∃ (p' : PMF G) (hp' : IsFinSupp p'),
      (p'.support : Set G) ⊆ (p.support : Set G) ∧
      (∀ x ∈ hp'.toFinset,
        (1 / 17 : ℝ) * collisionEnergy p' hp' ≤ (p' x).toReal ∧
          (p' x).toReal ≤ 17 * collisionEnergy p' hp') ∧
      ruzsaDistPMF p (p'.map Neg.neg) ≤ 134 * ruzsaDistPMF p (p.map Neg.neg) := by
  classical
  let sp := hp.toFinset; let hpdiff := isFinSupp_diffPMF hp; let Sdiff := hpdiff.toFinset
  let u : G → ℝ := fun h ↦ ((diffPMF p) h).toReal
  let d : ℝ := ruzsaDistPMF p (p.map Neg.neg)
  have hd0 : 0 ≤ d := ruzsaDistPMF_nonneg hp (hp.map Neg.neg)
  have hp_pos : ∀ x ∈ sp, 0 < (p x).toReal := fun x hx ↦
    ENNReal.toReal_pos ((p.mem_support_iff x).mp (hp.mem_toFinset.mp hx)) (p.apply_ne_top x)
  have hp0 : ∀ x ∉ sp, (p x).toReal = 0 := fun x hx ↦ by
    rw [(p.apply_eq_zero_iff x).mpr fun hm ↦ hx (hp.mem_toFinset.mpr hm), ENNReal.toReal_zero]
  let ψ : ℝ → ℝ := fun t ↦ t - 1 - Real.log t
  let Φ : G → G → ℝ := fun x y ↦ ψ (u (x - y) / (p x).toReal) + ψ (u (x - y) / (p y).toReal)
  have hΦ_nn : ∀ x ∈ sp, ∀ y ∈ sp, 0 ≤ Φ x y := fun x hx y hy ↦
    add_nonneg (psi_nonneg (div_pos (diffPMF_apply_pos_of_mem hp hx hy) (hp_pos x hx)))
      (psi_nonneg (div_pos (diffPMF_apply_pos_of_mem hp hx hy) (hp_pos y hy)))
  have hdouble : ∑ x ∈ sp, (p x).toReal * ∑ y ∈ sp, (p y).toReal * Φ x y ≤ 2 * d := by
    have heq : ∑ x ∈ sp, (p x).toReal * ∑ y ∈ sp, (p y).toReal * Φ x y =
        ∑ x ∈ sp, ∑ y ∈ sp, (p x).toReal * (p y).toReal * Φ x y :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ (mul_assoc _ _ _).symm
    rw [heq]; exact ruzsaDist_self_double_sum hp
  have hsp_ne : sp.Nonempty :=
    let ⟨x, hx⟩ := p.support_nonempty; ⟨x, hp.mem_toFinset.mpr hx⟩
  have hex_x0 : ∃ x₀ ∈ sp, ∑ y ∈ sp, (p y).toReal * Φ x₀ y ≤ 2 * d := by
    by_contra hno; push Not at hno
    have hgt : ∑ x ∈ sp, (p x).toReal * (2 * d) <
        ∑ x ∈ sp, (p x).toReal * ∑ y ∈ sp, (p y).toReal * Φ x y :=
      Finset.sum_lt_sum_of_nonempty hsp_ne fun x hx ↦
        mul_lt_mul_of_pos_left (hno x hx) (hp_pos x hx)
    rw [← Finset.sum_mul, sum_toReal_toFinset hp, one_mul] at hgt
    linarith only [hgt, hdouble]
  obtain ⟨x₀, hx₀, hx₀_bound⟩ := hex_x0
  let p₀ : ℝ := (p x₀).toReal; have hp₀_pos : 0 < p₀ := hp_pos x₀ hx₀
  let G₀ : Finset G := sp.filter (fun y ↦ Φ x₀ y ≤ 1 / 6); let B₀ : Finset G := sp \ G₀
  let δ : ℝ := ∑ y ∈ B₀, (p y).toReal; let m : ℝ := ∑ y ∈ G₀, (p y).toReal
  have hmδ : m + δ = 1 := by
    have hpart := Finset.sum_sdiff (Finset.filter_subset (fun y ↦ Φ x₀ y ≤ 1 / 6) sp)
      (f := fun y ↦ (p y).toReal)
    dsimp only [m, δ, B₀]; linarith only [hpart, sum_toReal_toFinset hp]
  have hδ_nn : 0 ≤ δ := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hm_le1 : m ≤ 1 := by linarith only [hmδ, hδ_nn]
  have hδ_le : δ ≤ 12 * d := by
    have h1 : (1 / 6 : ℝ) * δ ≤ ∑ y ∈ B₀, (p y).toReal * Φ x₀ y := by
      dsimp only [δ]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y hy ↦ ?_
      obtain ⟨hy_sp, hy_not⟩ := Finset.mem_sdiff.mp hy
      have hgt : 1 / 6 < Φ x₀ y := by
        by_contra hle; push Not at hle; exact hy_not (Finset.mem_filter.mpr ⟨hy_sp, hle⟩)
      nlinarith only [hp_pos y hy_sp, hgt]
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (s := sp) (t := G₀))
      (fun y hy _ ↦ mul_nonneg (hp_pos y hy).le (hΦ_nn x₀ hx₀ y hy))
    linarith only [h1, h2, hx₀_bound]
  have hm_lo : 99 / 100 < m := by linarith only [hmδ, hδ_le, hd]
  have hm_pos : 0 < m := by linarith only [hm_lo]
  have hG0_bounds : ∀ y ∈ G₀, (1 / 4 : ℝ) * p₀ < (p y).toReal ∧ (p y).toReal < 4 * p₀ := by
    intro y hy; obtain ⟨hy_sp, hy_le⟩ := Finset.mem_filter.mp hy
    have hψ1 := psi_nonneg (div_pos (diffPMF_apply_pos_of_mem hp hx₀ hy_sp) hp₀_pos)
    have hψ2 := psi_nonneg (div_pos (diffPMF_apply_pos_of_mem hp hx₀ hy_sp) (hp_pos y hy_sp))
    have h1 := psi_le_sixth_bounds (div_pos (diffPMF_apply_pos_of_mem hp hx₀ hy_sp) hp₀_pos)
      (by dsimp only [Φ, ψ, p₀] at hy_le hψ2 ⊢; linarith only [hy_le, hψ2])
    have h2 := psi_le_sixth_bounds
      (div_pos (diffPMF_apply_pos_of_mem hp hx₀ hy_sp) (hp_pos y hy_sp))
      (by dsimp only [Φ, ψ, p₀] at hy_le hψ1 ⊢; linarith only [hy_le, hψ1])
    have hu_lo : (1 / 2 : ℝ) * p₀ < u (x₀ - y) := (lt_div_iff₀ hp₀_pos).mp h1.1
    have hu_hi : u (x₀ - y) < 2 * p₀ := (div_lt_iff₀ hp₀_pos).mp h1.2
    have hy_lo : (1 / 2 : ℝ) * u (x₀ - y) < (p y).toReal := by
      have := (div_lt_iff₀ (hp_pos y hy_sp)).mp h2.2; linarith only [this]
    have hy_hi : (p y).toReal < 2 * u (x₀ - y) := by
      have := (lt_div_iff₀ (hp_pos y hy_sp)).mp h2.1; linarith only [this]
    exact ⟨by linarith only [hu_lo, hy_lo], by linarith only [hu_hi, hy_hi]⟩
  let w : G → ℝ≥0∞ := fun y ↦ if y ∈ G₀ then p y / ENNReal.ofReal m else 0
  have hw_sum : HasSum w 1 := by
    have hsum_eq : ∑ y ∈ G₀, w y = (∑ y ∈ G₀, p y) / ENNReal.ofReal m := by
      rw [ENNReal.sum_div]
      exact Finset.sum_congr rfl fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h
    have hnum : ∑ y ∈ G₀, p y = ENNReal.ofReal m := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun y _ ↦ (ENNReal.ofReal_toReal (p.apply_ne_top y)).symm
    have h1 : ∑ y ∈ G₀, w y = 1 := by
      rw [hsum_eq, hnum]
      exact ENNReal.div_self (ENNReal.ofReal_pos.mpr hm_pos).ne' ENNReal.ofReal_ne_top
    rw [← h1]
    exact hasSum_sum_of_ne_finset_zero fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hy
  let p' : PMF G := ⟨w, hw_sum⟩
  have hp'_supp : (p'.support : Set G) ⊆ (p.support : Set G) := by
    intro y hy; have hne : w y ≠ 0 := (p'.mem_support_iff y).mp hy
    by_cases hyG : y ∈ G₀
    · exact hp.mem_toFinset.mp (Finset.mem_filter.mp hyG).1
    · exact absurd (ite_eq_right_iff.mpr fun h ↦ absurd h hyG) hne
  have hp' : IsFinSupp p' := hp.subset hp'_supp
  have hp'_toFinset : hp'.toFinset = G₀ := by
    ext y; rw [hp'.mem_toFinset, p'.mem_support_iff]; change w y ≠ 0 ↔ y ∈ G₀
    by_cases hyG : y ∈ G₀
    · simp only [w, hyG, ↓reduceIte, ne_eq, ENNReal.div_eq_zero_iff, ENNReal.ofReal_ne_top,
        or_false, iff_true]
      exact (p.mem_support_iff y).mp (hp.mem_toFinset.mp (Finset.mem_filter.mp hyG).1)
    · simp [w, hyG]
  have hp'_apply_mem : ∀ y ∈ G₀, (p' y).toReal = (p y).toReal / m := fun y hy ↦ by
    change (w y).toReal = _; simp [w, hy, ENNReal.toReal_div, ENNReal.toReal_ofReal hm_pos.le]
  have hp'_apply_not_mem : ∀ y ∉ G₀, (p' y).toReal = 0 := fun y hy ↦ by
    change (w y).toReal = _; simp [w, hy]
  have hp'_unif : ∀ x ∈ hp'.toFinset,
      (1 / 17 : ℝ) * collisionEnergy p' hp' ≤ (p' x).toReal ∧
        (p' x).toReal ≤ 17 * collisionEnergy p' hp' := by
    have hE0'_bounds : (1 / 4 : ℝ) * p₀ ≤ collisionEnergy p' hp' ∧
        collisionEnergy p' hp' ≤ (17 / 4 : ℝ) * p₀ := by
      rw [collisionEnergy_def, hp'_toFinset]
      have hsum_p' : ∑ y ∈ G₀, (p' y).toReal = 1 := by
        rw [← hp'_toFinset]; exact sum_toReal_toFinset hp'
      have hlo : (1 / 4 : ℝ) * p₀ ≤ ∑ y ∈ G₀, (p' y).toReal ^ 2 := by
        have h1 : ∑ y ∈ G₀, ((1 / 4 : ℝ) * p₀) * (p' y).toReal ≤ ∑ y ∈ G₀, (p' y).toReal ^ 2 := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          rw [hp'_apply_mem y hy, sq]
          have hge : (1 / 4 : ℝ) * p₀ ≤ (p y).toReal / m := by
            rw [le_div_iff₀ hm_pos]
            nlinarith only [(hG0_bounds y hy).1, hm_le1, hp₀_pos]
          exact mul_le_mul_of_nonneg_right hge (div_nonneg ENNReal.toReal_nonneg hm_pos.le)
        rw [← Finset.mul_sum, hsum_p', mul_one] at h1; exact h1
      have hhi : ∑ y ∈ G₀, (p' y).toReal ^ 2 ≤ (17 / 4 : ℝ) * p₀ := by
        have h1 : ∑ y ∈ G₀, (p' y).toReal ^ 2 ≤ ∑ y ∈ G₀, ((17 / 4 : ℝ) * p₀) * (p' y).toReal := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          rw [hp'_apply_mem y hy, sq]
          have hle : (p y).toReal / m ≤ (17 / 4 : ℝ) * p₀ := by
            rw [div_le_iff₀ hm_pos]
            nlinarith only [(hG0_bounds y hy).2, hm_lo, hp₀_pos]
          exact mul_le_mul_of_nonneg_right hle (div_nonneg ENNReal.toReal_nonneg hm_pos.le)
        rw [← Finset.mul_sum, hsum_p', mul_one] at h1; exact h1
      exact ⟨hlo, hhi⟩
    intro x hx; rw [hp'_toFinset] at hx; rw [hp'_apply_mem x hx]
    have hpx_lo : (1 / 4 : ℝ) * p₀ ≤ (p x).toReal / m := by
      rw [le_div_iff₀ hm_pos]; nlinarith only [(hG0_bounds x hx).1, hm_le1, hp₀_pos]
    have hpx_hi : (p x).toReal / m ≤ (17 / 4 : ℝ) * p₀ := by
      rw [div_le_iff₀ hm_pos]; nlinarith only [(hG0_bounds x hx).2, hm_lo, hp₀_pos]
    exact ⟨by linarith only [hpx_lo, hE0'_bounds.2], by linarith only [hpx_hi, hE0'_bounds.1]⟩
  refine ⟨p', hp', hp'_supp, hp'_unif, ?_⟩
  let v : PMF G := (p.prod (p'.map Neg.neg)).map fun x ↦ x.1 + x.2
  have hv : IsFinSupp v := (hp.prod (hp'.map Neg.neg)).map _
  have hv_apply : ∀ h : G, (v h).toReal = ∑ x ∈ sp, (p x).toReal * (p' (x - h)).toReal := by
    intro h
    have hpmf : v h = ∑' x : G, p x * p' (x - h) := by
      simp only [v, PMF.map_apply, PMF.prod_apply]; rw [tsum_prod']
      refine tsum_congr fun x ↦ ?_
      rw [tsum_eq_single (h - x) fun y hy ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (eq_sub_of_add_eq' heq.symm) hy]
      rw [ite_eq_left_iff.mpr fun heq ↦ absurd (add_sub_cancel x h).symm heq]
      rw [tsum_eq_single (x - h) fun y hy ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (by
          calc y = -(-y) := (neg_neg y).symm
            _ = -(h - x) := by rw [← heq]
            _ = x - h := neg_sub h x) hy]
      simp [neg_sub]
    rw [hpmf, ENNReal.tsum_toReal_eq (fun x ↦ ENNReal.mul_ne_top (p.apply_ne_top x)
      (p'.apply_ne_top (x - h))), tsum_eq_sum (s := sp) (L := .unconditional _) fun x hx ↦ by
        rw [ENNReal.toReal_mul, hp0 x hx, zero_mul]]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  let a : G → ℝ := fun h ↦
    ∑ x ∈ sp, if x - h ∈ G₀ then (p x).toReal * (p (x - h)).toReal else 0
  let r : G → ℝ := fun h ↦
    ∑ x ∈ sp, if x - h ∈ B₀ then (p x).toReal * (p (x - h)).toReal else 0
  have ha_nn : ∀ h : G, 0 ≤ a h := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hr_nn : ∀ h : G, 0 ≤ r h := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have har_eq : ∀ h : G, a h + r h = u h := fun h ↦ by
    dsimp only [a, r, u]; rw [← Finset.sum_add_distrib, diffPMF_apply_toReal hp h]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hmem : x - h ∈ sp
    · by_cases hG : x - h ∈ G₀
      · have hnotB : x - h ∉ B₀ := fun hb ↦ (Finset.mem_sdiff.mp hb).2 hG
        simp [hG, hnotB]
      · have hB : x - h ∈ B₀ := Finset.mem_sdiff.mpr ⟨hmem, hG⟩
        simp [hG, hB]
    · have hnotG : x - h ∉ G₀ := fun hg ↦ hmem (Finset.mem_filter.mp hg).1
      have hnotB : x - h ∉ B₀ := fun hb ↦ hmem (Finset.mem_sdiff.mp hb).1
      simp [hnotG, hnotB, hp0 (x - h) hmem]
  have hv_eq_a : ∀ h : G, (v h).toReal = a h / m := fun h ↦ by
    rw [hv_apply h, Finset.sum_div]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hG : x - h ∈ G₀
    · simp [hG, hp'_apply_mem (x - h) hG, mul_div_assoc]
    · simp [hG, hp'_apply_not_mem (x - h) hG]
  have hv_sub_Sdiff : hv.toFinset ⊆ Sdiff := by
    intro h hh
    have hv_pos : 0 < (v h).toReal :=
      ENNReal.toReal_pos ((v.mem_support_iff h).mp (hv.mem_toFinset.mp hh)) (v.apply_ne_top h)
    rw [hv_eq_a] at hv_pos
    have ha_pos : 0 < a h := (div_pos_iff_of_pos_right hm_pos).mp hv_pos
    have hu_pos : 0 < u h := by linarith only [ha_pos, hr_nn h, har_eq h]
    exact hpdiff.mem_toFinset.mpr (((diffPMF p).mem_support_iff h).mpr fun h0 ↦ by
      have : u h = 0 := by simp [u, h0]
      linarith only [hu_pos, this])
  have ha_sum_m : ∑ h ∈ Sdiff, a h = m := by
    dsimp only [a]; rw [Finset.sum_comm]
    have hrow : ∀ x ∈ sp,
        ∑ h ∈ Sdiff, (if x - h ∈ G₀ then (p x).toReal * (p (x - h)).toReal else 0) =
          (p x).toReal * m := fun x hx ↦ by
      rw [sum_diff_sub_eq hp x hx
        (f := fun z ↦ if z ∈ G₀ then (p x).toReal * (p z).toReal else 0)
        (fun z hz ↦ by simp [show z ∉ G₀ from fun hg ↦ hz (Finset.mem_filter.mp hg).1])]
      rw [← Finset.sum_filter]
      have hfilt : sp.filter (· ∈ G₀) = G₀ := by
        ext y; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro hy; exact (Finset.mem_filter.mp hy).1
      rw [hfilt, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul, sum_toReal_toFinset hp, one_mul]
  have hr_sum_δ : ∑ h ∈ Sdiff, r h = δ := by
    dsimp only [r]; rw [Finset.sum_comm]
    have hrow : ∀ x ∈ sp,
        ∑ h ∈ Sdiff, (if x - h ∈ B₀ then (p x).toReal * (p (x - h)).toReal else 0) =
          (p x).toReal * δ := fun x hx ↦ by
      rw [sum_diff_sub_eq hp x hx
        (f := fun z ↦ if z ∈ B₀ then (p x).toReal * (p z).toReal else 0)
        (fun z hz ↦ by simp [show z ∉ B₀ from fun hb ↦ hz (Finset.mem_sdiff.mp hb).1])]
      rw [← Finset.sum_filter]
      have hfilt : sp.filter (· ∈ B₀) = B₀ := by
        ext y; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro hy; exact (Finset.mem_sdiff.mp hy).1
      rw [hfilt, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul, sum_toReal_toFinset hp, one_mul]
  have hu_pos_Sdiff : ∀ h ∈ Sdiff, 0 < u h := fun h hh ↦
    ENNReal.toReal_pos (((diffPMF p).mem_support_iff h).mp (hpdiff.mem_toFinset.mp hh))
      ((diffPMF p).apply_ne_top h)
  have hB0_nml_le : ∑ y ∈ B₀, Real.negMulLog (p y).toReal - 2 * d - δ ≤
      ∑ h ∈ Sdiff, r h * (-Real.log (u h)) := by
    have hrew : ∑ h ∈ Sdiff, r h * (-Real.log (u h)) =
        ∑ y ∈ B₀, ∑ x ∈ sp, (p x).toReal * (p y).toReal * (-Real.log (u (x - y))) := by
      have h1 : ∑ h ∈ Sdiff, r h * (-Real.log (u h)) =
          ∑ x ∈ sp, ∑ h ∈ Sdiff,
            (if x - h ∈ B₀ then (p x).toReal * (p (x - h)).toReal * (-Real.log (u h)) else 0) := by
        dsimp only [r]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun h _ ↦ by split_ifs <;> ring
      have h2 : ∀ x ∈ sp,
          ∑ h ∈ Sdiff,
            (if x - h ∈ B₀ then (p x).toReal * (p (x - h)).toReal * (-Real.log (u h)) else 0) =
            ∑ y ∈ B₀, (p x).toReal * (p y).toReal * (-Real.log (u (x - y))) := fun x hx ↦ by
        have hs := sum_diff_sub_eq hp x hx
          (f := fun z ↦ if z ∈ B₀ then (p x).toReal * (p z).toReal * (-Real.log (u (x - z))) else 0)
          (fun z hz ↦ by simp [show z ∉ B₀ from fun hb ↦ hz (Finset.mem_sdiff.mp hb).1])
        have hcongr : ∑ h ∈ Sdiff,
            (if x - h ∈ B₀ then (p x).toReal * (p (x - h)).toReal * (-Real.log (u h)) else 0) =
            ∑ h ∈ Sdiff,
              (if x - h ∈ B₀ then
                (p x).toReal * (p (x - h)).toReal * (-Real.log (u (x - (x - h)))) else 0) :=
          Finset.sum_congr rfl fun h _ ↦ by rw [sub_sub_self]
        rw [hcongr, hs, ← Finset.sum_filter]
        have hfilt : sp.filter (· ∈ B₀) = B₀ := by
          ext y; simp only [Finset.mem_filter, and_iff_right_iff_imp]
          intro hy; exact (Finset.mem_sdiff.mp hy).1
        rw [hfilt]
      rw [h1, Finset.sum_congr rfl h2, Finset.sum_comm]
    have hpsi_sum : ∑ y ∈ B₀, ∑ x ∈ sp,
        (p x).toReal * (p y).toReal * ψ (u (x - y) / (p y).toReal) ≤ 2 * d := by
      have hsub : ∑ y ∈ B₀, ∑ x ∈ sp,
          (p x).toReal * (p y).toReal * ψ (u (x - y) / (p y).toReal) ≤
          ∑ x ∈ sp, (p x).toReal * ∑ y ∈ sp, (p y).toReal * Φ x y := by
        calc ∑ y ∈ B₀, ∑ x ∈ sp, (p x).toReal * (p y).toReal * ψ (u (x - y) / (p y).toReal)
            ≤ ∑ y ∈ sp, ∑ x ∈ sp, (p x).toReal * (p y).toReal * ψ (u (x - y) / (p y).toReal) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (s := sp) (t := G₀))
                fun y hy _ ↦ Finset.sum_nonneg fun x hx ↦
                  mul_nonneg (mul_nonneg (hp_pos x hx).le (hp_pos y hy).le)
                    (psi_nonneg (div_pos (diffPMF_apply_pos_of_mem hp hx hy) (hp_pos y hy)))
          _ ≤ ∑ y ∈ sp, ∑ x ∈ sp, (p x).toReal * (p y).toReal * Φ x y := by
              refine Finset.sum_le_sum fun y hy ↦ Finset.sum_le_sum fun x hx ↦ ?_
              have h1 := psi_nonneg (div_pos (diffPMF_apply_pos_of_mem hp hx hy) (hp_pos x hx))
              have hxy_nn := mul_nonneg (hp_pos x hx).le (hp_pos y hy).le
              dsimp only [Φ, ψ, u] at h1 ⊢; nlinarith only [hxy_nn, h1]
          _ = ∑ x ∈ sp, (p x).toReal * ∑ y ∈ sp, (p y).toReal * Φ x y := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _
      linarith only [hsub, hdouble]
    have hlog_le : ∀ y ∈ B₀, ∀ x ∈ sp,
        (p x).toReal * Real.negMulLog (p y).toReal -
          (p x).toReal * (p y).toReal * (-Real.log (u (x - y))) ≤
          (p x).toReal * (p y).toReal * ψ (u (x - y) / (p y).toReal) +
            (p x).toReal * (p y).toReal := fun y hy x hx ↦ by
      have hy_sp := (Finset.mem_sdiff.mp hy).1
      have hpy := hp_pos y hy_sp
      have hu_xy := diffPMF_apply_pos_of_mem hp hx hy_sp
      let t := u (x - y) / (p y).toReal
      have ht : 0 < t := div_pos hu_xy hpy
      have hlog_half := Real.log_le_sub_one_of_pos (half_pos ht)
      rw [Real.log_div ht.ne' two_ne_zero] at hlog_half
      have h2_lt := Real.log_two_lt_d9
      have ht_ineq : Real.log t ≤ ψ t + 1 := by dsimp only [ψ]; linarith only [hlog_half, h2_lt]
      have hm := mul_le_mul_of_nonneg_left ht_ineq (mul_nonneg (hp_pos x hx).le hpy.le)
      have hlhs : (p x).toReal * (p y).toReal * Real.log t =
          (p x).toReal * Real.negMulLog (p y).toReal -
            (p x).toReal * (p y).toReal * (-Real.log (u (x - y))) := by
        dsimp only [t]; rw [Real.log_div hu_xy.ne' hpy.ne']; simp only [Real.negMulLog]; ring
      have hrhs : (p x).toReal * (p y).toReal * (ψ t + 1) =
          (p x).toReal * (p y).toReal * ψ (u (x - y) / (p y).toReal) +
            (p x).toReal * (p y).toReal := by dsimp only [t]; ring
      linarith only [hm, hlhs, hrhs]
    have hsum_log := Finset.sum_le_sum fun y hy ↦ Finset.sum_le_sum fun x hx ↦ hlog_le y hy x hx
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_log
    have hs_delta : ∑ y ∈ B₀, ∑ x ∈ sp, (p x).toReal * (p y).toReal = δ :=
      Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.sum_mul, sum_toReal_toFinset hp, one_mul]
    have hs_nml : ∑ y ∈ B₀, ∑ x ∈ sp, (p x).toReal * Real.negMulLog (p y).toReal =
        ∑ y ∈ B₀, Real.negMulLog (p y).toReal :=
      Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.sum_mul, sum_toReal_toFinset hp, one_mul]
    rw [hs_delta, hs_nml, ← hrew] at hsum_log
    linarith only [hsum_log, hpsi_sum]
  have ha_nml_sum : ∑ h ∈ Sdiff, Real.negMulLog (a h) ≤
      entropyPMF (diffPMF p) - ∑ y ∈ B₀, Real.negMulLog (p y).toReal + 2 * d + 2 * δ := by
    have hterm : ∀ h ∈ Sdiff, Real.negMulLog (a h) ≤
        Real.negMulLog (u h) - r h * (-Real.log (u h)) + r h := fun h hh ↦ by
      have hu_pos := hu_pos_Sdiff h hh
      rw [← har_eq h] at hu_pos ⊢
      exact negMulLog_sub_le (ha_nn h) (hr_nn h) hu_pos
    have hsum := Finset.sum_le_sum hterm
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
    rw [← entropyPMF_eq_sum hpdiff, hr_sum_δ] at hsum
    linarith only [hsum, hB0_nml_le]
  have hlog_m_bounds : -2 * δ ≤ Real.log m ∧ Real.log m ≤ 0 := by
    refine ⟨?_, Real.log_nonpos hm_pos.le hm_le1⟩
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hm_pos)
    rw [one_div, Real.log_inv] at h1
    have h2 : m⁻¹ - 1 ≤ 2 * δ := by
      rw [inv_eq_one_div, div_sub_one hm_pos.ne', div_le_iff₀ hm_pos]
      nlinarith only [hmδ, hm_lo, hδ_nn]
    linarith only [h1, h2]
  have hHv_le : entropyPMF v ≤
      (1 / m) * (entropyPMF (diffPMF p) -
        ∑ y ∈ B₀, Real.negMulLog (p y).toReal + 2 * d + 2 * δ) := by
    rw [entropyPMF_eq_sum_of_subset (hv.coe_toFinset ▸ Finset.coe_subset.mpr hv_sub_Sdiff)]
    have hterm : ∀ h ∈ Sdiff, Real.negMulLog (v h).toReal =
        (1 / m) * Real.negMulLog (a h) + (a h / m) * Real.log m := fun h _ ↦ by
      rw [hv_eq_a h]; simp only [Real.negMulLog]
      rcases eq_or_lt_of_le (ha_nn h) with ha0 | ha_pos
      · simp [← ha0]
      · rw [Real.log_div ha_pos.ne' hm_pos.ne']; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.sum_div, ha_sum_m, div_self hm_pos.ne', one_mul]
    have hm_inv_nn : 0 ≤ 1 / m := by positivity
    linarith only [mul_le_mul_of_nonneg_left ha_nml_sum hm_inv_nn, hlog_m_bounds.2]
  have hHp'_ge : (1 / m) * (entropyPMF p - ∑ y ∈ B₀, Real.negMulLog (p y).toReal) - 2 * δ ≤
      entropyPMF p' := by
    rw [entropyPMF_eq_sum_of_subset (hp'_supp.trans (by rw [hp.coe_toFinset]))]
    have hterm : ∀ y ∈ sp, Real.negMulLog (p' y).toReal =
        (if y ∈ G₀ then (1 / m) * Real.negMulLog (p y).toReal + ((p y).toReal / m) * Real.log m
          else 0) := fun y hy ↦ by
      by_cases hyG : y ∈ G₀
      · simp only [hyG, ↓reduceIte, hp'_apply_mem y hyG, Real.negMulLog]
        rw [Real.log_div (hp_pos y hy).ne' hm_pos.ne']; ring
      · simp [hyG, hp'_apply_not_mem y hyG]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : sp.filter (· ∈ G₀) = G₀ := by
      ext y; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hy; exact (Finset.mem_filter.mp hy).1
    rw [hfilt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
    have hm_sum_eq : ∑ y ∈ G₀, (p y).toReal = m := rfl
    rw [hm_sum_eq, div_self hm_pos.ne', one_mul]
    have hpart := Finset.sum_sdiff (Finset.filter_subset (fun y ↦ Φ x₀ y ≤ 1 / 6) sp)
      (f := fun y ↦ Real.negMulLog (p y).toReal)
    change ∑ y ∈ B₀, Real.negMulLog (p y).toReal + ∑ y ∈ G₀, Real.negMulLog (p y).toReal =
      ∑ y ∈ sp, Real.negMulLog (p y).toReal at hpart
    rw [← entropyPMF_eq_sum hp] at hpart
    have hG0_eq : ∑ y ∈ G₀, Real.negMulLog (p y).toReal =
        entropyPMF p - ∑ y ∈ B₀, Real.negMulLog (p y).toReal := by linarith only [hpart]
    rw [hG0_eq]; linarith only [hlog_m_bounds.1]
  have hHp_bound : entropyPMF p ≤ 2 * d + Real.log (4 / p₀) := by
    rw [entropyPMF_eq_sum hp]
    have hpt : ∀ y ∈ sp, Real.negMulLog (p y).toReal ≤
        (p y).toReal * Φ x₀ y + (p y).toReal * Real.log (4 / p₀) := fun y hy ↦ by
      have hsym := psi_symm_lower hp₀_pos (hp_pos y hy) (diffPMF_apply_pos_of_mem hp hx₀ hy)
      have hle_num : p₀ ^ 2 ≤ (p₀ + (p y).toReal) ^ 2 := by nlinarith only [hp₀_pos, hp_pos y hy]
      have hdiv_le :
          p₀ / (4 * (p y).toReal) ≤ (p₀ + (p y).toReal) ^ 2 / (4 * p₀ * (p y).toReal) := by
        have h1 : p₀ / (4 * (p y).toReal) = p₀ ^ 2 / (4 * p₀ * (p y).toReal) := by
          have := hp₀_pos.ne'; field_simp
        rw [h1]
        exact div_le_div_of_nonneg_right hle_num
          (mul_nonneg (mul_nonneg (by norm_num) hp₀_pos.le) (hp_pos y hy).le)
      have hlog1 := Real.log_le_log (div_pos hp₀_pos (mul_pos (by norm_num) (hp_pos y hy))) hdiv_le
      rw [Real.log_div hp₀_pos.ne' (mul_pos (by norm_num) (hp_pos y hy)).ne',
        Real.log_mul (by norm_num) (hp_pos y hy).ne'] at hlog1
      have hm := mul_le_mul_of_nonneg_left (hlog1.trans hsym) (hp_pos y hy).le
      rw [Real.log_div (by norm_num : (4 : ℝ) ≠ 0) hp₀_pos.ne']
      simp only [Real.negMulLog]; dsimp only [Φ, ψ, p₀] at hm ⊢
      have hring1 : (p y).toReal *
          (Real.log (p x₀).toReal - (Real.log 4 + Real.log (p y).toReal)) =
          -(p y).toReal * Real.log (p y).toReal -
            (p y).toReal * (Real.log 4 - Real.log (p x₀).toReal) := by
        ring
      linarith only [hm, hring1]
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal_toFinset hp, one_mul] at hsum
    linarith only [hsum, hx₀_bound]
  have hδ_log_bound : δ * Real.log (4 / p₀) ≤
      ∑ y ∈ B₀, Real.negMulLog (p y).toReal + 5 * δ + 6 * d := by
    have hpt : ∀ y ∈ B₀, (p y).toReal * Real.log (4 / p₀) ≤
        Real.negMulLog (p y).toReal + 5 * (p y).toReal + 3 * ((p y).toReal * Φ x₀ y) := by
      intro y hy; have hy_sp := (Finset.mem_sdiff.mp hy).1; have hpy := hp_pos y hy_sp
      by_cases hcase1 : (p y).toReal < 16 * p₀
      · have hle_div : 4 / p₀ ≤ 64 / (p y).toReal := by
          rw [div_le_div_iff₀ hp₀_pos hpy]; linarith only [hcase1]
        have hlog := Real.log_le_log (div_pos (by norm_num) hp₀_pos) hle_div
        rw [Real.log_div (by norm_num : (4 : ℝ) ≠ 0) hp₀_pos.ne',
          Real.log_div (by norm_num : (64 : ℝ) ≠ 0) hpy.ne'] at hlog
        have h64 : Real.log 64 ≤ 5 := by
          have h2 := Real.log_two_lt_d9
          have hpow : Real.log 64 = 6 * Real.log 2 := by
            rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
          linarith only [h2, hpow]
        have hm := mul_le_mul_of_nonneg_left hlog hpy.le
        rw [Real.log_div (by norm_num : (4 : ℝ) ≠ 0) hp₀_pos.ne']
        simp only [Real.negMulLog]
        have hΦ_term : 0 ≤ 3 * ((p y).toReal * Φ x₀ y) :=
          mul_nonneg (by norm_num) (mul_nonneg hpy.le (hΦ_nn x₀ hx₀ y hy_sp))
        nlinarith only [hm, h64, hpy, hΦ_term]
      · push Not at hcase1
        have hsym := psi_symm_lower hp₀_pos hpy (diffPMF_apply_pos_of_mem hp hx₀ hy_sp)
        have hle_num : (p y).toReal ^ 2 ≤ (p₀ + (p y).toReal) ^ 2 := by
          nlinarith only [hp₀_pos, hpy]
        have hdiv_le : (p y).toReal / (4 * p₀) ≤
            (p₀ + (p y).toReal) ^ 2 / (4 * p₀ * (p y).toReal) := by
          have h1 : (p y).toReal / (4 * p₀) = (p y).toReal ^ 2 / (4 * p₀ * (p y).toReal) := by
            have := hpy.ne'; field_simp
          rw [h1]
          exact div_le_div_of_nonneg_right hle_num
            (mul_nonneg (mul_nonneg (by norm_num) hp₀_pos.le) hpy.le)
        have hlog1 :=
          (Real.log_le_log (div_pos hpy (mul_pos (by norm_num) hp₀_pos)) hdiv_le).trans hsym
        have h4_le : (4 : ℝ) ≤ (p y).toReal / (4 * p₀) := by
          rw [le_div_iff₀ (mul_pos (by norm_num) hp₀_pos)]; linarith only [hcase1]
        have h16_le : Real.log 16 ≤ 2 * Real.log ((p y).toReal / (4 * p₀)) := by
          have h16 : Real.log 16 = 2 * Real.log 4 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
          have hlog4_le := Real.log_le_log (by norm_num) h4_le
          linarith only [h16, hlog4_le]
        have hprod_eq : Real.log (4 / p₀) =
            -Real.log (p y).toReal + Real.log 16 + Real.log ((p y).toReal / (4 * p₀)) := by
          rw [Real.log_div (by norm_num : (4 : ℝ) ≠ 0) hp₀_pos.ne',
            Real.log_div hpy.ne' (mul_pos (by norm_num) hp₀_pos).ne',
            Real.log_mul (by norm_num) hp₀_pos.ne']
          have h16 : Real.log 16 = 2 * Real.log 4 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
          linarith only [h16]
        have hlog_tot : Real.log (4 / p₀) ≤ -Real.log (p y).toReal + 3 * Φ x₀ y := by
          have hlog3 := mul_le_mul_of_nonneg_left hlog1 (by norm_num : (0 : ℝ) ≤ 3)
          dsimp only [Φ, ψ, u, p₀] at hlog3 hprod_eq h16_le ⊢
          linarith only [hprod_eq, h16_le, hlog3]
        have hm := mul_le_mul_of_nonneg_left hlog_tot hpy.le
        simp only [Real.negMulLog]
        have h5 : 0 ≤ 5 * (p y).toReal := by positivity
        nlinarith only [hm, h5]
    have hsum := Finset.sum_le_sum hpt
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (s := sp) (t := G₀))
      (fun y hy _ ↦ mul_nonneg (hp_pos y hy).le (hΦ_nn x₀ hx₀ y hy))
    change δ * Real.log (4 / p₀) ≤
      ∑ y ∈ B₀, Real.negMulLog (p y).toReal + 5 * δ + 3 * ∑ y ∈ B₀, (p y).toReal * Φ x₀ y at hsum
    linarith only [hsum, hsub, hx₀_bound]
  have hδ_Hp : δ * entropyPMF p ≤
      2 * δ * d + ∑ y ∈ B₀, Real.negMulLog (p y).toReal + 5 * δ + 6 * d := by
    have hm := mul_le_mul_of_nonneg_left hHp_bound hδ_nn
    linarith only [hm, hδ_log_bound]
  rw [ruzsaDistPMF_def]
  change entropyPMF v - (1 / 2 : ℝ) * entropyPMF p -
    (1 / 2 : ℝ) * entropyPMF (p'.map Neg.neg) ≤ 134 * d
  rw [entropyPMF_map_neg]
  have hHu : entropyPMF (diffPMF p) = entropyPMF p + d := by
    have := entropyPMF_diffPMF_sub_eq p; dsimp only [d]; linarith only [this]
  have hcomb : entropyPMF v - (1 / 2 : ℝ) * entropyPMF p - (1 / 2 : ℝ) * entropyPMF p' ≤
      (1 / m) * (3 * d + 2 * δ +
        (1 / 2 : ℝ) * (δ * entropyPMF p - ∑ y ∈ B₀, Real.negMulLog (p y).toReal)) + δ := by
    have h1 : (1 / m) * (entropyPMF p + d - ∑ y ∈ B₀, Real.negMulLog (p y).toReal + 2 * d + 2 * δ) -
        (1 / 2 : ℝ) * entropyPMF p -
        (1 / 2 : ℝ) * ((1 / m) * (entropyPMF p - ∑ y ∈ B₀, Real.negMulLog (p y).toReal) - 2 * δ) =
        (1 / m) * (3 * d + 2 * δ + (1 / 2 : ℝ) * ((1 - m) * entropyPMF p -
          ∑ y ∈ B₀, Real.negMulLog (p y).toReal)) + δ := by
      have := hm_pos.ne'; field_simp; ring
    have h1m : 1 - m = δ := by linarith only [hmδ]
    rw [hHu] at hHv_le; rw [h1m] at h1; linarith only [hHv_le, hHp'_ge, h1]
  have hinner_le : 3 * d + 2 * δ +
      (1 / 2 : ℝ) * (δ * entropyPMF p - ∑ y ∈ B₀, Real.negMulLog (p y).toReal) ≤
      6 * d + (9 / 2 : ℝ) * δ + δ * d := by linarith only [hδ_Hp]
  have hcomb' : entropyPMF v - (1 / 2 : ℝ) * entropyPMF p - (1 / 2 : ℝ) * entropyPMF p' ≤
      (1 / m) * (6 * d + (9 / 2 : ℝ) * δ + δ * d) + δ :=
    hcomb.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hinner_le (div_nonneg zero_le_one hm_pos.le)) δ)
  have hdiv_le :
      (1 / m) * (6 * d + (9 / 2 : ℝ) * δ + δ * d) ≤ 2 * (6 * d + (9 / 2 : ℝ) * δ + δ * d) := by
    have hnn : 0 ≤ 6 * d + (9 / 2 : ℝ) * δ + δ * d := by positivity
    have hm_inv : 1 / m ≤ 2 := by rw [div_le_iff₀ hm_pos]; linarith only [hm_lo]
    exact mul_le_mul_of_nonneg_right hm_inv hnn
  have hδd : δ * d ≤ d := by nlinarith only [hδ_nn, hδ_le, hd0, hd]
  linarith only [hcomb', hdiv_le, hδ_le, hδd]

/-- **Small-distance subgroup approximation** (`[Theorem 1.3]{gmt}`, Green--Manners--Tao):
if $p, q$ are finitely supported distributions on an additive abelian group $G$ with
$\mathrm{d}[p; -q] < 10^{-10}$, then there exists a finite subgroup $H \le G$ such that
$\mathrm{d}[p; U_H] \le 8 \cdot 10^8\,\mathrm{d}[p; -q]$. Moreover, if $0 \in S = -S$ contains
$\mathrm{supp}(p) \cup \mathrm{supp}(q)$, then $H \subseteq 6S$. -/
theorem exists_subgroup_ruzsaDist_le_of_lt {p q : PMF G} (hp : IsFinSupp p) (hq : IsFinSupp q)
    (hdist : ruzsaDistPMF p (q.map Neg.neg) < 1 / 10000000000) :
    ∃ (H : AddSubgroup G) (_ : Finite H),
      ruzsaDistPMF p (uniformSubgroupPMF H) ≤ 800000000 * ruzsaDistPMF p (q.map Neg.neg) ∧
      ∀ {S : Set G}, 0 ∈ S → (∀ x ∈ S, -x ∈ S) →
        (p.support : Set G) ⊆ S → (q.support : Set G) ⊆ S →
        (H : Set G) ⊆ S + S + S + S + S + S := by
  classical
  let ε := ruzsaDistPMF p (q.map Neg.neg)
  have hε_lt : ε < 1 / 10000000000 := hdist
  have hε0 : 0 ≤ ε := ruzsaDistPMF_nonneg hp (hq.map Neg.neg)
  have hd_self : ruzsaDistPMF p (p.map Neg.neg) ≤ 2 * ε :=
    ruzsaDistPMF_neg_self_le_two_mul hp (hq.map Neg.neg)
  obtain ⟨p', hp', hp'_supp, hunif', hdist_pp'⟩ :=
    exists_no_spike_truncation hp (by linarith only [hd_self, hε_lt])
  let ε' := ruzsaDistPMF p' (p'.map Neg.neg)
  have hε'_nonneg : 0 ≤ ε' := ruzsaDistPMF_nonneg hp' (hp'.map Neg.neg)
  have hε'_le : ε' ≤ 540 * ε := by
    have h1 := ruzsaDistPMF_neg_self_le_two_mul hp' (hp.map Neg.neg)
    have h2 := ruzsaDistPMF_comm p' (p.map Neg.neg)
    have h3 := ruzsaDistPMF_neg_both p (p'.map Neg.neg)
    have hpp' : (p'.map Neg.neg).map Neg.neg = p' := by
      rw [PMF.map_comp]; convert PMF.map_id p' using 2; ext x; simp
    rw [hpp'] at h3
    change ε' ≤ 2 * ruzsaDistPMF p' (p.map Neg.neg) at h1
    dsimp only [ε] at hd_self hε0 ⊢
    linarith only [h1, h2, h3, hdist_pp', hd_self, hε0]
  have hε'_lt : ε' < 1 / 18000000 := by linarith only [hε'_le, hε_lt]
  let hpdiff := isFinSupp_diffPMF hp'; let Sdiff := hpdiff.toFinset
  let u : G → ℝ := fun h ↦ ((diffPMF p') h).toReal; let E₀ := collisionEnergy p' hp'
  have hE0 : 0 < E₀ := collisionEnergy_pos hp'
  have hu_nonneg : ∀ h : G, 0 ≤ u h := fun _ ↦ ENNReal.toReal_nonneg
  have hu_pos : ∀ h ∈ Sdiff, 0 < u h := fun h hh ↦
    ENNReal.toReal_pos (((diffPMF p').mem_support_iff h).mp (hpdiff.mem_toFinset.mp hh))
      ((diffPMF p').apply_ne_top h)
  have hu_le_E0 : ∀ h : G, u h ≤ E₀ := fun h ↦ diffPMF_apply_toReal_le hp' h
  have hu_sum1 : ∑ h ∈ Sdiff, u h = 1 := sum_toReal_toFinset hpdiff
  have hkl : ∑ h ∈ Sdiff, u h * Real.log (E₀ / u h) ≤ 44065 * ε' :=
    kl_collision_sum_le_of_uniform hp' hunif'
  have hkl_nonneg : ∀ h ∈ Sdiff, 0 ≤ u h * Real.log (E₀ / u h) := fun h hh ↦
    mul_nonneg (hu_pos h hh).le (Real.log_nonneg ((one_le_div (hu_pos h hh)).mpr (hu_le_E0 h)))
  let A : Finset G := Sdiff.filter (fun h ↦ (11 / 12 : ℝ) * E₀ < u h)
  have h0_A : (0 : G) ∈ A := by
    refine Finset.mem_filter.mpr
      ⟨hpdiff.mem_toFinset.mpr ((diffPMF p').mem_support_iff 0 |>.mpr ?_), ?_⟩
    · intro h0; have h0' := diffPMF_apply_zero_toReal hp'
      rw [h0, ENNReal.toReal_zero] at h0'; linarith only [h0', hE0]
    · rw [show u 0 = E₀ from diffPMF_apply_zero_toReal hp']; linarith only [hE0]
  have hA_neg : ∀ a ∈ A, -a ∈ A := by
    intro a ha; obtain ⟨haS, haE⟩ := Finset.mem_filter.mp ha
    have huneg : u (-a) = u a := congrArg ENNReal.toReal (diffPMF_apply_neg p' a)
    refine Finset.mem_filter.mpr
      ⟨hpdiff.mem_toFinset.mpr ((diffPMF p').mem_support_iff (-a) |>.mpr ?_), ?_⟩
    · rw [diffPMF_apply_neg]
      exact ((diffPMF p').mem_support_iff a).mp (hpdiff.mem_toFinset.mp haS)
    · linarith only [huneg, haE]
  have hcompA_sum : ∑ h ∈ Sdiff \ A, u h ≤ 528792 * ε' := by
    have hlog12 : (1 / 12 : ℝ) ≤ Real.log (12 / 11) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 12)
      have hinv : Real.log (11 / 12) = -Real.log (12 / 11) := by rw [← Real.log_inv]; norm_num
      linarith only [h, hinv]
    have hterm : ∀ h ∈ Sdiff \ A, (1 / 12 : ℝ) * u h ≤ u h * Real.log (E₀ / u h) := by
      intro h hh; obtain ⟨hhS, hhnotA⟩ := Finset.mem_sdiff.mp hh
      have hh_pos := hu_pos h hhS
      have hh_le : u h ≤ (11 / 12 : ℝ) * E₀ := by
        by_contra hgt; push Not at hgt; exact hhnotA (Finset.mem_filter.mpr ⟨hhS, hgt⟩)
      have hdiv_ge : (12 / 11 : ℝ) ≤ E₀ / u h := by rw [le_div_iff₀ hh_pos]; linarith only [hh_le]
      nlinarith only [hh_pos, hlog12.trans (Real.log_le_log (by norm_num) hdiv_ge)]
    have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset (s := Sdiff) (t := A)) (fun h hh _ ↦ hkl_nonneg h hh)
    have hsum12 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum12; linarith only [hsum12, hsum_sub, hkl, hε'_nonneg]
  have hA_sum : 1 - 528792 * ε' ≤ ∑ h ∈ A, u h := by
    have hpart := Finset.sum_sdiff (Finset.filter_subset (fun h ↦ (11 / 12 : ℝ) * E₀ < u h) Sdiff)
      (f := u)
    linarith only [hpart, hu_sum1, hcompA_sum]
  have hA_card : 1 - 528792 * ε' ≤ (A.card : ℝ) * E₀ := by
    have hle : ∑ h ∈ A, u h ≤ ∑ _h ∈ A, E₀ := Finset.sum_le_sum fun h _ ↦ hu_le_E0 h
    rw [Finset.sum_const, nsmul_eq_mul] at hle; linarith only [hA_sum, hle]
  have hAA_lo : ∀ z ∈ A + A, (2 / 3 : ℝ) * E₀ < u z ∧ z ∈ Sdiff := by
    intro z hz; obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := Finset.mem_add.mp hz
    have hu1 := (Finset.mem_filter.mp hh₁).2
    have hu2 := (Finset.mem_filter.mp (hA_neg h₂ hh₂)).2
    have htri := l2_shift_triangle hp' h₁ (-h₂); rw [sub_neg_eq_add] at htri
    have huz : (2 / 3 : ℝ) * E₀ < u (h₁ + h₂) := by
      dsimp only [u, E₀] at hu1 hu2 ⊢; linarith only [htri, hu1, hu2, hE0]
    refine ⟨huz, hpdiff.mem_toFinset.mpr (((diffPMF p').mem_support_iff (h₁ + h₂)).mpr fun h0 ↦ ?_)⟩
    have h0' : u (h₁ + h₂) = 0 := by simp [u, h0]
    linarith only [huz, h0', hE0]
  have hfreiman_cond : 2 * (A + A).card < 3 * A.card := by
    have hcs_pairs : (1 - 528792 * ε') ^ 2 ≤ E₀ * ∑ h₁ ∈ A, ∑ h₂ ∈ A, u (h₁ - h₂) := by
      let S_supp := hp'.toFinset
      let g : G → ℝ := fun x ↦ ∑ h ∈ A, (p' (x - h)).toReal
      have hlin : ∑ h ∈ A, u h = ∑ x ∈ S_supp, (p' x).toReal * g x := by
        calc ∑ h ∈ A, u h = ∑ h ∈ A, ∑ x ∈ S_supp, (p' x).toReal * (p' (x - h)).toReal :=
              Finset.sum_congr rfl fun h _ ↦ diffPMF_apply_toReal hp' h
          _ = ∑ x ∈ S_supp, ∑ h ∈ A, (p' x).toReal * (p' (x - h)).toReal := Finset.sum_comm
          _ = ∑ x ∈ S_supp, (p' x).toReal * g x :=
              Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_supp (fun x ↦ (p' x).toReal) g
      have hsq_p : ∑ x ∈ S_supp, (p' x).toReal ^ 2 = E₀ := (collisionEnergy_def p' hp').symm
      have hsq_g : ∑ x ∈ S_supp, g x ^ 2 ≤ ∑ h₁ ∈ A, ∑ h₂ ∈ A, u (h₁ - h₂) := by
        have hg_exp : ∀ x ∈ S_supp, g x ^ 2 =
            ∑ h₁ ∈ A, ∑ h₂ ∈ A, (p' (x - h₁)).toReal * (p' (x - h₂)).toReal := fun x _ ↦ by
          dsimp only [g]; rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun h₁ _ ↦ Finset.mul_sum _ _ _
        rw [Finset.sum_congr rfl hg_exp, Finset.sum_comm]
        refine Finset.sum_le_sum fun h₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun h₂ _ ↦ ?_
        let S₁ := S_supp.image (· + h₁)
        have hp0 : ∀ x ∉ S_supp, (p' x).toReal = 0 := fun x hx ↦ by
          rw [(p'.apply_eq_zero_iff x).mpr fun hm ↦ hx (hp'.mem_toFinset.mpr hm),
            ENNReal.toReal_zero]
        have hle_u : ∑ x ∈ S_supp, (p' (x - h₁)).toReal * (p' (x - h₂)).toReal ≤
            ∑ x ∈ S_supp ∪ S₁, (p' (x - h₁)).toReal * (p' (x - h₂)).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            fun _ _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        have heq_S1 : ∑ x ∈ S_supp ∪ S₁, (p' (x - h₁)).toReal * (p' (x - h₂)).toReal =
            ∑ x ∈ S₁, (p' (x - h₁)).toReal * (p' (x - h₂)).toReal :=
          (Finset.sum_subset Finset.subset_union_right fun x _ hx ↦ by
            have hxh1 : x - h₁ ∉ S_supp := fun hm ↦
              hx (Finset.mem_image.mpr ⟨x - h₁, hm, sub_add_cancel x h₁⟩)
            rw [hp0 (x - h₁) hxh1, zero_mul]).symm
        have hinj1 : Set.InjOn (· + h₁) (S_supp : Set G) := fun _ _ _ _ h ↦ add_right_cancel h
        have hshift_eq : ∑ x ∈ S₁, (p' (x - h₁)).toReal * (p' (x - h₂)).toReal = u (h₂ - h₁) := by
          dsimp only [u]
          rw [Finset.sum_image hinj1, diffPMF_apply_toReal hp' (h₂ - h₁)]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [add_sub_cancel_right y h₁, show y + h₁ - h₂ = y - (h₂ - h₁) by abel]
        have hneg_u : u (h₂ - h₁) = u (h₁ - h₂) := by
          rw [← neg_sub h₁ h₂]; exact congrArg ENNReal.toReal (diffPMF_apply_neg p' (h₁ - h₂))
        linarith only [hle_u, heq_S1, hshift_eq, hneg_u]
      have hsq_lo : (1 - 528792 * ε') ^ 2 ≤ (∑ h ∈ A, u h) ^ 2 := by
        nlinarith only [hA_sum, hε'_lt]
      rw [← hlin, hsq_p] at hcs
      nlinarith only [hsq_lo, hcs, hsq_g, hE0]
    let fib : G → Finset (G × G) := fun z ↦ (A ×ˢ A).filter (fun q ↦ q.1 - q.2 = z)
    have hmaps : ∀ q ∈ A ×ˢ A, q.1 - q.2 ∈ A + A := fun q hq ↦ by
      rw [sub_eq_add_neg]; exact Finset.add_mem_add (Finset.mem_product.mp hq).1
        (hA_neg _ (Finset.mem_product.mp hq).2)
    have hfib_sum : ∑ h₁ ∈ A, ∑ h₂ ∈ A, u (h₁ - h₂) = ∑ z ∈ A + A, ((fib z).card : ℝ) * u z := by
      have hprod : ∑ h₁ ∈ A, ∑ h₂ ∈ A, u (h₁ - h₂) = ∑ q ∈ A ×ˢ A, u (q.1 - q.2) :=
        (Finset.sum_product (s := A) (t := A) (f := fun q : G × G ↦ u (q.1 - q.2))).symm
      rw [hprod, ← Finset.sum_fiberwise_of_maps_to hmaps
        (g := fun q : G × G ↦ q.1 - q.2) (f := fun q : G × G ↦ u (q.1 - q.2))]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hconst : ∑ q ∈ fib z, u (q.1 - q.2) = ∑ _q ∈ fib z, u z :=
        Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hfib_card_le : ∀ z ∈ A + A, ((fib z).card : ℝ) ≤ (A.card : ℝ) := fun z _ ↦ by
      have hinj : Set.InjOn (Prod.fst : G × G → G) (fib z : Set (G × G)) := by
        intro q₁ hq₁ q₂ hq₂ hfst
        have heq1 : q₁.1 - q₁.2 = z := (Finset.mem_filter.mp hq₁).2
        have heq2 : q₂.1 - q₂.2 = z := (Finset.mem_filter.mp hq₂).2
        exact Prod.ext hfst (sub_right_inj.mp (hfst ▸ (heq1.trans heq2.symm)))
      exact_mod_cast Finset.card_le_card_of_injOn Prod.fst
        (fun q hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1) hinj
    have hfib_card_sum : ∑ z ∈ A + A, ((fib z).card : ℝ) = (A.card : ℝ) * (A.card : ℝ) := by
      have hnat : ∑ z ∈ A + A, (fib z).card = (A ×ˢ A).card :=
        (Finset.card_eq_sum_card_fiberwise hmaps).symm
      have hcast : ((∑ z ∈ A + A, (fib z).card : ℕ) : ℝ) = ((A ×ˢ A).card : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sum, Finset.card_product, Nat.cast_mul] at hcast; exact hcast
    have hsum_AA_le : ∑ z ∈ A + A, u z ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ (hAA_lo z hz).2)
        fun h _ _ ↦ hu_nonneg h).trans hu_sum1.le
    have hdiff_lo : ((2 / 3 : ℝ) * E₀) *
        (((A + A).card : ℝ) * (A.card : ℝ) - (A.card : ℝ) * (A.card : ℝ)) ≤
        (A.card : ℝ) - (1 - 528792 * ε') ^ 2 / E₀ := by
      have h1 : ((2 / 3 : ℝ) * E₀) * ∑ z ∈ A + A, ((A.card : ℝ) - ((fib z).card : ℝ)) ≤
          ∑ z ∈ A + A, ((A.card : ℝ) - ((fib z).card : ℝ)) * u z := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z hz ↦ ?_
        have hnn : 0 ≤ (A.card : ℝ) - ((fib z).card : ℝ) := sub_nonneg.mpr (hfib_card_le z hz)
        nlinarith only [hnn, (hAA_lo z hz).1]
      have h2 : ∑ z ∈ A + A, ((A.card : ℝ) - ((fib z).card : ℝ)) =
          ((A + A).card : ℝ) * (A.card : ℝ) - (A.card : ℝ) * (A.card : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hfib_card_sum]
      have h3 : ∑ z ∈ A + A, ((A.card : ℝ) - ((fib z).card : ℝ)) * u z =
          (A.card : ℝ) * ∑ z ∈ A + A, u z - ∑ z ∈ A + A, ((fib z).card : ℝ) * u z := by
        simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h4 : (1 - 528792 * ε') ^ 2 / E₀ ≤ ∑ z ∈ A + A, ((fib z).card : ℝ) * u z := by
        rw [div_le_iff₀ hE0, mul_comm _ E₀, ← hfib_sum]; exact hcs_pairs
      have h5 : (A.card : ℝ) * ∑ z ∈ A + A, u z ≤ (A.card : ℝ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) hsum_AA_le
      rw [h2] at h1; linarith only [h1, h3, h4, h5]
    have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0_A⟩)
    have hreal : (2 * ((A + A).card : ℝ)) < 3 * (A.card : ℝ) := by
      have hA_card_hi : (A.card : ℝ) * E₀ ≤ 1 + 48071 * ε' := by
        have hgap : ∀ h ∈ A, (11 / 12 : ℝ) * (E₀ - u h) ≤ u h * Real.log (E₀ / u h) := by
          intro h hh
          obtain ⟨hhS, hhu⟩ := Finset.mem_filter.mp hh
          have hh_pos := hu_pos h hhS
          have hlog := Real.log_le_sub_one_of_pos (div_pos hh_pos hE0)
          have hinv : Real.log (u h / E₀) = -Real.log (E₀ / u h) := by
            rw [← Real.log_inv, inv_div]
          rw [hinv] at hlog
          have hm := mul_le_mul_of_nonneg_left
            (by linarith only [hlog] : 1 - u h / E₀ ≤ Real.log (E₀ / u h)) hh_pos.le
          have h1 : (11 / 12 : ℝ) * (E₀ - u h) ≤ u h * (1 - u h / E₀) := by
            have hprod : u h * (1 - u h / E₀) * E₀ = u h * (E₀ - u h) := by field_simp
            have hle : (11 / 12 : ℝ) * E₀ * (E₀ - u h) ≤ u h * (E₀ - u h) :=
              mul_le_mul_of_nonneg_right hhu.le (sub_nonneg.mpr (hu_le_E0 h))
            have hlhs_eq : ((11 / 12 : ℝ) * (E₀ - u h)) * E₀ =
                (11 / 12 : ℝ) * E₀ * (E₀ - u h) := by ring
            exact (mul_le_mul_iff_of_pos_right hE0).mp (by linarith only [hle, hprod, hlhs_eq])
          linarith only [h1, hm]
        have hsum_gap := Finset.sum_le_sum hgap
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_gap
        have hsum_A_le1 : ∑ h ∈ A, u h ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Sdiff)
            fun h _ _ ↦ hu_nonneg h).trans hu_sum1.le
        have hkl_A : ∑ h ∈ A, u h * Real.log (E₀ / u h) ≤ 44065 * ε' :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Sdiff)
            fun h hh _ ↦ hkl_nonneg h hh).trans hkl
        linarith only [hsum_gap, hsum_A_le1, hkl_A, hε'_nonneg]
      have hm_E0 := mul_le_mul_of_nonneg_right hdiff_lo hE0.le
      have hdiv_cancel : ((A.card : ℝ) - (1 - 528792 * ε') ^ 2 / E₀) * E₀ =
          (A.card : ℝ) * E₀ - (1 - 528792 * ε') ^ 2 := by rw [sub_mul, div_mul_cancel₀ _ hE0.ne']
      have hring_lhs : ((2 / 3 : ℝ) * E₀) *
          (((A + A).card : ℝ) * (A.card : ℝ) - (A.card : ℝ) * (A.card : ℝ)) * E₀ =
          ((A.card : ℝ) * E₀) *
            ((2 / 3 : ℝ) * (((A + A).card : ℝ) * E₀ - (A.card : ℝ) * E₀)) := by
        ring
      rw [hring_lhs, hdiv_cancel] at hm_E0
      have hlhs_le : (A.card : ℝ) * E₀ - (1 - 528792 * ε') ^ 2 ≤ 1105655 * ε' := by
        nlinarith only [hA_card_hi, sq_nonneg (528792 * ε')]
      have hM_lo : (9 / 10 : ℝ) ≤ (A.card : ℝ) * E₀ := by linarith only [hA_card, hε'_lt]
      have hrhs_ge : (27 / 100 : ℝ) ≤
          ((A.card : ℝ) * E₀) * ((1 / 3 : ℝ) * ((A.card : ℝ) * E₀)) := by
        nlinarith only [hM_lo]
      have hrhs_lt : (A.card : ℝ) * E₀ - (1 - 528792 * ε') ^ 2 <
          ((A.card : ℝ) * E₀) * ((1 / 3 : ℝ) * ((A.card : ℝ) * E₀)) := by
        linarith only [hlhs_le, hrhs_ge, hε'_lt]
      have hAE_pos : 0 < (A.card : ℝ) * E₀ := mul_pos hA_pos hE0
      have hlt1 : (2 / 3 : ℝ) * (((A + A).card : ℝ) * E₀ - (A.card : ℝ) * E₀) <
          (1 / 3 : ℝ) * ((A.card : ℝ) * E₀) :=
        (mul_lt_mul_iff_of_pos_left hAE_pos).mp (hm_E0.trans_lt hrhs_lt)
      exact (mul_lt_mul_iff_of_pos_right hE0).mp (by linarith only [hlt1])
    exact_mod_cast hreal
  obtain ⟨H, hH_fin, hH_carrier⟩ := freiman_three_halves_subgroup h0_A hA_neg hfreiman_cond
  have hH_iff : ∀ x : G, x ∈ H ↔ x ∈ A + A := fun x ↦ by
    rw [← SetLike.mem_coe, hH_carrier]; exact Finset.mem_coe
  have hA_sub_AA : A ⊆ A + A := fun a ha ↦ by rw [← add_zero a]; exact Finset.add_mem_add ha h0_A
  have hH_lower : ∀ h ∈ H, (1 - 705040 * ε') * E₀ ≤ u h := by
    rcases eq_or_lt_of_le hε'_nonneg with hε_zero | hε_pos
    · intro h hh
      have hhS : h ∈ Sdiff := (hAA_lo h ((hH_iff h).mp hh)).2
      have hh_pos := hu_pos h hhS
      have hkl_zero : u h * Real.log (E₀ / u h) = 0 := by
        have hle := Finset.single_le_sum hkl_nonneg hhS; have hnn := hkl_nonneg h hhS
        linarith only [hle, hkl, hε_zero, hnn]
      have hlog_zero : Real.log (E₀ / u h) = 0 := (mul_eq_zero.mp hkl_zero).resolve_left hh_pos.ne'
      have hdiv_one : E₀ / u h = 1 :=
        (Real.log_eq_zero.mp hlog_zero).resolve_left (div_pos hE0 hh_pos).ne' |>.resolve_right (by
          have := div_pos hE0 hh_pos; linarith only [this])
      have hu_eq : u h = E₀ := (div_eq_one_iff_eq hh_pos.ne').mp hdiv_one |>.symm
      rw [← hε_zero, hu_eq]; ring_nf; exact le_rfl
    · let θ : ℝ := max (11 / 12 : ℝ) (1 - 176260 * ε')
      let B : Finset G := Sdiff.filter (fun h ↦ θ * E₀ < u h)
      have h6_le_θ : (1 - 176260 * ε') * E₀ ≤ θ * E₀ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hE0.le
      have hB_sub_A : B ⊆ A := fun h hh ↦ by
        obtain ⟨hhS, hhθ⟩ := Finset.mem_filter.mp hh
        have h11 : (11 / 12 : ℝ) * E₀ ≤ θ * E₀ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hE0.le
        exact Finset.mem_filter.mpr ⟨hhS, by linarith only [h11, hhθ]⟩
      have hB_sub_AA : B ⊆ A + A := hB_sub_A.trans hA_sub_AA
      have hcompB_sum : ∑ h ∈ Sdiff \ B, u h ≤ 1 / 4 := by
        rcases le_total (1 - 176260 * ε') (11 / 12 : ℝ) with hmax | hmax
        · have hBA : B = A := by ext h; simp only [B, A, θ, Finset.mem_filter, max_eq_left hmax]
          rw [hBA]; linarith only [hcompA_sum, hε'_lt]
        · have hθ_eq : θ = 1 - 176260 * ε' := max_eq_right hmax
          have h6ε : 176260 * ε' ≤ 1 / 12 := by linarith only [hmax]
          have hlog_alpha : 176260 * ε' ≤ Real.log (1 / (1 - 176260 * ε')) := by
            have h1 :=
              Real.log_le_sub_one_of_pos (by linarith only [h6ε] : (0 : ℝ) < 1 - 176260 * ε')
            rw [one_div, Real.log_inv]; linarith only [h1]
          have htermB : ∀ h ∈ Sdiff \ B, (176260 * ε') * u h ≤ u h * Real.log (E₀ / u h) := by
            intro h hh; obtain ⟨hhS, hhnotB⟩ := Finset.mem_sdiff.mp hh
            have hh_pos := hu_pos h hhS
            have hh_le : u h ≤ (1 - 176260 * ε') * E₀ := by
              by_contra hgt; push Not at hgt
              exact hhnotB (Finset.mem_filter.mpr ⟨hhS, by rw [hθ_eq]; exact hgt⟩)
            have hdiv_ge : 1 / (1 - 176260 * ε') ≤ E₀ / u h := by
              rw [div_le_div_iff₀ (by linarith only [h6ε]) hh_pos]; linarith only [hh_le]
            have hlog_ge : 176260 * ε' ≤ Real.log (E₀ / u h) :=
              hlog_alpha.trans (Real.log_le_log (one_div_pos.mpr (by linarith only [h6ε])) hdiv_ge)
            nlinarith only [hh_pos, hlog_ge]
          have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.sdiff_subset (s := Sdiff) (t := B)) (fun h hh _ ↦ hkl_nonneg h hh)
          have hsum6 := Finset.sum_le_sum htermB; rw [← Finset.mul_sum] at hsum6
          have h6_le2 : (176260 * ε') * ∑ h ∈ Sdiff \ B, u h ≤ 44065 * ε' := by
            linarith only [hsum6, hsum_sub, hkl]
          nlinarith only [h6_le2, hε_pos]
      have hB_sum : 3 / 4 ≤ ∑ h ∈ B, u h := by
        have hpart := Finset.sum_sdiff (Finset.filter_subset (fun h ↦ θ * E₀ < u h) Sdiff) (f := u)
        linarith only [hpart, hu_sum1, hcompB_sum]
      have hB_card : 3 / 4 ≤ (B.card : ℝ) * E₀ := by
        have hle : ∑ h ∈ B, u h ≤ ∑ _h ∈ B, E₀ := Finset.sum_le_sum fun h _ ↦ hu_le_E0 h
        rw [Finset.sum_const, nsmul_eq_mul] at hle; linarith only [hB_sum, hle]
      have hcard_pig : (A + A).card < 2 * B.card := by
        have hreal : ((A + A).card : ℝ) < 2 * (B.card : ℝ) := by
          have hAA_bound : ((A + A).card : ℝ) * ((2 / 3 : ℝ) * E₀) < 1 := by
            have h0_AA : (0 : G) ∈ A + A := by
              rw [← add_zero (0 : G)]; exact Finset.add_mem_add h0_A h0_A
            have hstrict : ∑ _z ∈ A + A, (2 / 3 : ℝ) * E₀ < ∑ z ∈ A + A, u z :=
              Finset.sum_lt_sum_of_nonempty ⟨0, h0_AA⟩ fun z hz ↦ (hAA_lo z hz).1
            rw [Finset.sum_const, nsmul_eq_mul] at hstrict
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ (hAA_lo z hz).2)
              (fun h _ _ ↦ hu_nonneg h)
            linarith only [hstrict, hle, hu_sum1]
          have h1 : ((A + A).card : ℝ) * E₀ < 3 / 2 := by
            have hmul : ((A + A).card : ℝ) * E₀ =
                (3 / 2 : ℝ) * (((A + A).card : ℝ) * ((2 / 3 : ℝ) * E₀)) := by ring
            linarith only [hAA_bound, hmul]
          have h2 : (3 / 2 : ℝ) ≤ (2 * (B.card : ℝ)) * E₀ := by
            rw [show (2 * (B.card : ℝ)) * E₀ = 2 * ((B.card : ℝ) * E₀) by ring]
            linarith only [hB_card]
          exact (mul_lt_mul_iff_of_pos_right hE0).mp (h1.trans_le h2)
        exact_mod_cast hreal
      intro h hh
      let B' := B.image (h + ·)
      have hB'_sub : B' ⊆ A + A := fun x hx ↦ by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
        exact (hH_iff (h + b)).mp (H.add_mem hh ((hH_iff b).mpr (hB_sub_AA hb)))
      have hB'_card : B'.card = B.card :=
        Finset.card_image_of_injective B (fun _ _ heq ↦ add_left_cancel heq)
      have hunion_le : (B ∪ B').card ≤ (A + A).card :=
        Finset.card_le_card (Finset.union_subset hB_sub_AA hB'_sub)
      have hcu := Finset.card_union_add_card_inter B B'
      obtain ⟨b₁, hb₁_inter⟩ := Finset.card_pos.mp (by omega : 0 < (B ∩ B').card)
      obtain ⟨hb₁, hb₁'⟩ := Finset.mem_inter.mp hb₁_inter
      obtain ⟨b₂, hb₂, hb_eq⟩ := Finset.mem_image.mp hb₁'
      have hh_eq : h = b₁ - b₂ := by rw [← hb_eq, add_sub_cancel_right]
      have hb₁_gt : (1 - 176260 * ε') * E₀ < u b₁ := by
        have h1 := (Finset.mem_filter.mp hb₁).2; linarith only [h1, h6_le_θ]
      have hb₂_gt : (1 - 176260 * ε') * E₀ < u b₂ := by
        have h1 := (Finset.mem_filter.mp hb₂).2; linarith only [h1, h6_le_θ]
      have htri := l2_shift_triangle hp' b₁ b₂
      rw [← hh_eq] at htri; dsimp only [u, E₀] at hb₁_gt hb₂_gt ⊢
      linarith only [htri, hb₁_gt, hb₂_gt, hE0]
  let _ : Fintype H := Fintype.ofFinite H
  have hH_card_eq : (A + A).card = Nat.card H := by
    have himg : (Finset.univ.image (Subtype.val : H → G)) = A + A := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨u, hu⟩ ↦ (hH_iff x).mp (hu ▸ u.2), fun hx ↦ ⟨⟨x, (hH_iff x).mpr hx⟩, rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
      Nat.card_eq_fintype_card]
  have hH_card_upper : (Nat.card H : ℝ) * ((1 - 705040 * ε') * E₀) ≤ 1 := by
    have hle1 : ∑ _h ∈ A + A, (1 - 705040 * ε') * E₀ ≤ ∑ h ∈ A + A, u h :=
      Finset.sum_le_sum fun h hh ↦ hH_lower h ((hH_iff h).mpr hh)
    rw [Finset.sum_const, hH_card_eq, nsmul_eq_mul] at hle1
    have hle2 := Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ (hAA_lo z hz).2)
      (fun h _ _ ↦ hu_nonneg h)
    linarith only [hle1, hle2, hu_sum1]
  have h1_24_pos : 0 < 1 - 705040 * ε' := by linarith only [hε'_lt]
  have hcardH_pos : (0 : ℝ) < Nat.card H := by
    rw [← hH_card_eq, Nat.cast_pos, Finset.card_pos]
    exact ⟨0, by rw [← add_zero (0 : G)]; exact Finset.add_mem_add h0_A h0_A⟩
  have hlogH_bound : Real.log (Nat.card H) - entropyPMF p' ≤ 1410080 * ε' := by
    have hle_div : (Nat.card H : ℝ) * (1 - 705040 * ε') ≤ 1 / E₀ := by
      rw [le_div_iff₀ hE0]; linarith only [hH_card_upper]
    have hlog := Real.log_le_log (mul_pos hcardH_pos h1_24_pos) hle_div
    rw [Real.log_mul hcardH_pos.ne' h1_24_pos.ne', one_div, Real.log_inv] at hlog
    have hlog24 : -Real.log (1 - 705040 * ε') ≤ 1410080 * ε' := by
      have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1_24_pos)
      rw [one_div, Real.log_inv] at h1
      have h2 : (1 - 705040 * ε')⁻¹ - 1 ≤ 1410080 * ε' := by
        have heq : (1 - 705040 * ε')⁻¹ - 1 = 705040 * ε' / (1 - 705040 * ε') := by field_simp; ring
        rw [heq, div_le_iff₀ h1_24_pos]; nlinarith only [hε'_nonneg, hε'_lt]
      linarith only [h1, h2]
    have hjensen := neg_log_collisionEnergy_le hp'; linarith only [hlog, hlog24, hjensen]
  let π := QuotientAddGroup.mk' H; let Z' := p'.map π
  have hZ' : IsFinSupp Z' := hp'.map π
  have hZ'_p0 : (3 / 4 : ℝ) < (((Z'.prod Z').map fun v ↦ v.1 - v.2) 0).toReal := by
    have hmap0 : ((Z'.prod Z').map fun v ↦ v.1 - v.2) 0 = (diffPMF p').map π 0 := by
      have h1 : (fun v : (G ⧸ H) × (G ⧸ H) ↦ v.1 - v.2) ∘ (fun u : G × G ↦ (π u.1, π u.2)) =
          π ∘ (fun u : G × G ↦ u.1 - u.2) := by ext u; simp [map_sub]
      have hind : AreIndepRV (p'.prod p') Prod.fst Prod.snd := by
        rw [areIndepRV_def, map_fst_prod_pmf, map_snd_prod_pmf]; exact PMF.map_id _
      have h2 : (p'.prod p').map (fun u : G × G ↦ (π u.1, π u.2)) = Z'.prod Z' := by
        have hc := (areIndepRV_def _ _ _).mp (hind.comp π π)
        rw [← PMF.map_comp, ← PMF.map_comp, map_fst_prod_pmf, map_snd_prod_pmf] at hc; exact hc
      rw [diffPMF_def, ← h2, PMF.map_comp, PMF.map_comp, h1]
    have hsum_AA : (((diffPMF p').map π) 0).toReal = ∑ h ∈ A + A, u h := by
      have hpmf : ((diffPMF p').map π) 0 = ∑' h : G, if h ∈ H then (diffPMF p') h else 0 := by
        simp only [PMF.map_apply]; refine tsum_congr fun h ↦ ?_
        have hiff : (0 = π h) ↔ (h ∈ H) := by
          rw [eq_comm, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        by_cases hh : h ∈ H
        · simp [hh, hiff.mpr hh]
        · simp [hh, show (0 : G ⧸ H) ≠ π h from fun heq ↦ hh (hiff.mp heq)]
      rw [hpmf, ENNReal.tsum_toReal_eq (fun h ↦ by
        split_ifs
        · exact (diffPMF p').apply_ne_top h
        · simp), tsum_eq_sum (s := A + A) (L := .unconditional _) (fun h hh ↦ by
          have hhH : h ∉ H := fun hm ↦ hh ((hH_iff h).mp hm); simp [hhH])]
      refine Finset.sum_congr rfl fun h hh ↦ ?_; simp [(hH_iff h).mpr hh]; dsimp only [u]
    rw [hmap0, hsum_AA]
    have hle_A : ∑ h ∈ A, u h ≤ ∑ h ∈ A + A, u h :=
      Finset.sum_le_sum_of_subset_of_nonneg hA_sub_AA (fun h _ _ ↦ hu_nonneg h)
    linarith only [hA_sum, hle_A, hε'_lt]
  have hHZ'_bound : entropyPMF Z' ≤ 15 * ε' := by
    have h1 := entropyPMF_sub_self_quotient_bound hZ' hZ'_p0
    have h2 := ruzsaDistPMF_quotient_neg_self_le H hp'; linarith only [h1, h2]
  have hp'_H : ruzsaDistPMF p' (uniformSubgroupPMF H) ≤ 1410095 * ε' := by
    rw [ruzsaDistPMF_def, entropyPMF_add_uniformSubgroupPMF H hp',
      entropyPMF_uniformSubgroupPMF H]
    change Real.log (Nat.card H) + entropyPMF Z' - (1 / 2 : ℝ) * entropyPMF p' -
      (1 / 2 : ℝ) * Real.log (Nat.card H) ≤ 1410095 * ε'
    have hHp'_nn := entropyPMF_nonneg p'
    linarith only [hlogH_bound, hHZ'_bound, hHp'_nn, hε'_nonneg]
  have htri_p : ruzsaDistPMF p (uniformSubgroupPMF H) ≤
      ruzsaDistPMF p (p'.map Neg.neg) + ruzsaDistPMF p' (uniformSubgroupPMF H) :=
    ruzsaDistPMF_triangle_neg_mid hp hp' (isFinSupp_uniformSubgroupPMF H)
  refine ⟨H, hH_fin, ?_, ?_⟩
  · have h220 : ruzsaDistPMF p (p'.map Neg.neg) ≤ 268 * ε := by
      dsimp only [ε] at hd_self; linarith only [hdist_pp', hd_self]
    dsimp only [ε] at h220 hε'_le hε0; linarith only [htri_p, h220, hp'_H, hε'_le, hε0]
  · intro S h0S hnegS hpS _ h H_mem
    have hh_AA : h ∈ A + A := (hH_iff h).mp H_mem
    have hA_sub_2S : ∀ a ∈ A, a ∈ S + S := by
      intro a ha
      have ha_supp : a ∈ (diffPMF p').support :=
        hpdiff.mem_toFinset.mp (Finset.mem_filter.mp ha).1
      rw [diffPMF_def, PMF.support_map, PMF.support_prod] at ha_supp
      obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := ha_supp
      dsimp only; rw [sub_eq_add_neg]
      exact Set.add_mem_add (hpS (hp'_supp hx)) (hnegS y (hpS (hp'_supp hy)))
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Finset.mem_add.mp hh_AA
    obtain ⟨s₁, hs₁, s₂, hs₂, ha₁_eq⟩ := Set.mem_add.mp (hA_sub_2S a₁ ha₁)
    obtain ⟨s₃, hs₃, s₄, hs₄, ha₂_eq⟩ := Set.mem_add.mp (hA_sub_2S a₂ ha₂)
    have h4S : a₁ + a₂ ∈ S + S + S + S := by
      rw [← ha₁_eq, ← ha₂_eq]
      have h1234 : s₁ + s₂ + s₃ + s₄ ∈ S + S + S + S :=
        Set.add_mem_add (Set.add_mem_add (Set.add_mem_add hs₁ hs₂) hs₃) hs₄
      convert h1234 using 1; abel
    simpa only [add_zero] using Set.add_mem_add (Set.add_mem_add h4S h0S) h0S

/-- **Small-multidistance subgroup approximation** (`Proposition \label{multi-vsmall}`):
if $I$ is a finite indexing set of size $m \ge 2$ and $X_I = (X_i)_{i \in I}$ is a tuple of
$G$-valued random variables with $\mathrm{D}[X_I] < 10^{-10}$, then there exists a finite
subgroup $H \le G$ such that
$\sum_{i \in I} \mathrm{d}[X_i; U_H] \le (8 \cdot 10^8 + 1) m\,\mathrm{D}[X_I]$.
Moreover, if $0 \in S = -S$ contains $X_i(\omega)$ for all $i \in I$ and
$\omega \in \mathrm{supp}(P)$, then $H \subseteq 6S$. -/
theorem multi_vsmall {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (hm : 2 ≤ Fintype.card ι) {P : PMF Ω} (hP : IsFinSupp P) (X : ι → Ω → G)
    (hmd : multidistRV P X < 1 / 10000000000) :
    ∃ (H : AddSubgroup G) (_ : Finite H),
      ∑ i, ruzsaDistRV P (X i) (uniformSubgroupPMF H) (fun h ↦ (h : G)) ≤
        800000001 * (Fintype.card ι : ℝ) * multidistRV P X ∧
      ∀ {S : Set G}, 0 ∈ S → (∀ x ∈ S, -x ∈ S) →
        (∀ i ω, ω ∈ P.support → X i ω ∈ S) →
        (H : Set G) ⊆ S + S + S + S + S + S := by
  classical
  have hne_ι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let ε := multidistRV P X; have hε0 : 0 ≤ ε := multidistRV_nonneg P X (fun i ↦ hP.map (X i))
  let m : ℝ := (Fintype.card ι : ℝ)
  have hm_ge2 : (2 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hm
  have hsum_off := sum_ruzsaDist_neg_le_mul_multidist hm hP X
  have hoff_eq : ∑ p ∈ Finset.univ.offDiag, ruzsaDistRV P (X p.1) P (X p.2) =
      ∑ i : ι, ∑ k ∈ Finset.univ.erase i, ruzsaDistRV P (X i) P (X k) := by
    have hpart : (Finset.univ : Finset ι).offDiag =
        Finset.univ.biUnion fun i ↦ (Finset.univ.erase i).image fun k ↦ (i, k) := by
      ext ⟨i, k⟩; simp [Finset.mem_offDiag, eq_comm]
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_image]; intro a _ b _ hab; exact (Prod.mk.inj hab).2
    · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨b, _, hab⟩ := Finset.mem_image.mp hp2
      exact hij (Prod.mk.inj hab).1.symm
  rw [hoff_eq] at hsum_off
  have hex_i₀ :
      ∃ i₀ : ι, ∑ k ∈ Finset.univ.erase i₀, ruzsaDistRV P (X i₀) P (X k) ≤ (m - 1) * ε := by
    by_contra hno; push Not at hno
    have hgt : ∑ _i : ι, (m - 1) * ε <
        ∑ i : ι, ∑ k ∈ Finset.univ.erase i, ruzsaDistRV P (X i) P (X k) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hno i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hgt
    have hmul : m * ((m - 1) * ε) = m * (m - 1) * ε := by ring
    linarith only [hgt, hmul, hsum_off]
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  have herase_ne : (Finset.univ.erase i₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]; omega
  have herase_card : ((Finset.univ.erase i₀).card : ℝ) = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
  have hex_j₀ : ∃ j₀ ∈ Finset.univ.erase i₀, ruzsaDistRV P (X i₀) P (X j₀) ≤ ε := by
    by_contra hno; push Not at hno
    have hgt : ∑ _k ∈ Finset.univ.erase i₀, ε <
        ∑ k ∈ Finset.univ.erase i₀, ruzsaDistRV P (X i₀) P (X k) :=
      Finset.sum_lt_sum_of_nonempty herase_ne fun k hk ↦ hno k hk
    rw [Finset.sum_const, nsmul_eq_mul, herase_card] at hgt; linarith only [hgt, hi₀]
  obtain ⟨j₀, _, hj₀⟩ := hex_j₀
  let p := P.map (X i₀); let q := (P.map (X j₀)).map Neg.neg
  have hp : IsFinSupp p := hP.map (X i₀); have hq : IsFinSupp q := (hP.map (X j₀)).map Neg.neg
  have hq_neg : q.map Neg.neg = P.map (X j₀) := by
    dsimp only [q]; rw [PMF.map_comp]; convert PMF.map_id (P.map (X j₀)) using 2; ext x; simp
  have hpq_lt : ruzsaDistPMF p (q.map Neg.neg) < 1 / 10000000000 := by
    rw [hq_neg]; exact hj₀.trans_lt hmd
  obtain ⟨H, hH_fin, hdist_H, hsupp_H⟩ := exists_subgroup_ruzsaDist_le_of_lt hp hq hpq_lt
  have hdist_i₀ : ruzsaDistPMF (P.map (X i₀)) (uniformSubgroupPMF H) ≤ 800000000 * ε := by
    have h1 : ruzsaDistPMF p (q.map Neg.neg) ≤ ε := by rw [hq_neg]; exact hj₀
    linarith only [hdist_H, h1]
  have hdist_rv_eq : ∀ k : ι,
      ruzsaDistRV P (X k) (uniformSubgroupPMF H) (fun h ↦ (h : G)) =
        ruzsaDistPMF (P.map (X k)) (uniformSubgroupPMF H) := fun k ↦ by
    have hid : (fun h : G ↦ (h : G)) = id := rfl; rw [ruzsaDistRV_def, hid, PMF.map_id]
  have hdist_k : ∀ k : ι,
      ruzsaDistPMF (P.map (X k)) (uniformSubgroupPMF H) ≤
        800000000 * ε + ruzsaDistRV P (X i₀) P (X k) := fun k ↦ by
    have htri := ruzsaDistPMF_triangle_neg_mid (isFinSupp_uniformSubgroupPMF H) hp (hP.map (X k))
    have hcomm1 := ruzsaDistPMF_comm (P.map (X k)) (uniformSubgroupPMF H)
    have hcomm2 := ruzsaDistPMF_comm (uniformSubgroupPMF H) (p.map Neg.neg)
    have hneg_H : ruzsaDistPMF (p.map Neg.neg) (uniformSubgroupPMF H) =
        ruzsaDistPMF p (uniformSubgroupPMF H) := by
      calc ruzsaDistPMF (p.map Neg.neg) (uniformSubgroupPMF H)
          = ruzsaDistPMF (p.map Neg.neg) ((uniformSubgroupPMF H).map Neg.neg) := by
            rw [uniformSubgroupPMF_map_neg]
        _ = ruzsaDistPMF p (uniformSubgroupPMF H) := ruzsaDistPMF_neg_both p (uniformSubgroupPMF H)
    rw [ruzsaDistRV_def]; dsimp only [p] at htri hcomm2 hneg_H
    linarith only [htri, hcomm1, hcomm2, hneg_H, hdist_i₀]
  refine ⟨H, hH_fin, ?_, ?_⟩
  · simp_rw [hdist_rv_eq]; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have herase_le :
        ∑ k ∈ Finset.univ.erase i₀, ruzsaDistPMF (P.map (X k)) (uniformSubgroupPMF H) ≤
          800000001 * (m - 1) * ε := by
      calc ∑ k ∈ Finset.univ.erase i₀, ruzsaDistPMF (P.map (X k)) (uniformSubgroupPMF H)
          ≤ ∑ k ∈ Finset.univ.erase i₀, (800000000 * ε + ruzsaDistRV P (X i₀) P (X k)) :=
            Finset.sum_le_sum fun k _ ↦ hdist_k k
        _ = (m - 1) * (800000000 * ε) +
              ∑ k ∈ Finset.univ.erase i₀, ruzsaDistRV P (X i₀) P (X k) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, herase_card]
        _ ≤ (m - 1) * (800000000 * ε) + (m - 1) * ε := by linarith only [hi₀]
        _ = 800000001 * (m - 1) * ε := by ring
    have hfinal : 800000000 * ε + 800000001 * (m - 1) * ε ≤ 800000001 * m * ε := by
      nlinarith only [hε0, hm_ge2]
    linarith only [hdist_i₀, herase_le, hfinal]
  · intro S h0S hnegS hXS
    have hpS : (p.support : Set G) ⊆ S := by
      dsimp only [p]; rw [PMF.support_map]; rintro _ ⟨ω, hω, rfl⟩; exact hXS i₀ ω hω
    have hqS : (q.support : Set G) ⊆ S := by
      dsimp only [q]; rw [PMF.support_map, PMF.support_map]
      rintro _ ⟨_, ⟨ω, hω, rfl⟩, rfl⟩; exact hnegS _ (hXS j₀ ω hω)
    exact hsupp_H h0S hnegS hpS hqS

end SmallDistanceSubgroup

end Papers.arxiv_2404_02244

end
