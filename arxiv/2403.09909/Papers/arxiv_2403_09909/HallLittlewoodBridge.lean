module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Huang, "Cokernels of random matrix
   products and flag Cohen--Lenstra heuristic", arXiv:2403.09909,
   https://arxiv.org/abs/2403.09909v1, DOI: https://doi.org/10.1515/forum-2024-0129. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.GreenPolynomial
public import Papers.arxiv_2403_09909.DiagramPGroup
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.QuotientGroup.Basic
/-!
# Hall--Littlewood Polynomials and Finite Abelian $p$-Group Bridge
Hall--Littlewood polynomial and finite abelian $p$-group bridge supporting Proposition 5.1 of
Yifeng Huang, *Cokernels of random matrix products and flag
Cohen--Lenstra heuristic* (`arXiv:2403.09909`), under standard Lean axioms:
1. **Principal specialization** and **diagram-indexed $p$-groups**: re-exported from
   `Papers.arxiv_2403_09909.DiagramPGroup`.
2. **Elementary-abelian quotients and Pieri coefficients**: `elemQuotCount_eq_hlPieriCoeff`.
3. **Skew Hall--Littlewood functions and quotient subgroup counts**: `hlStructConst`,
   `skewHallLittlewoodQ`, `skewHallLittlewoodP`, `skewHallLittlewoodPEval`,
   `skewHallLittlewoodQ_principalPsumSpec`, `skewHallLittlewoodPEval_eq_quotSubgroupCount`.
## Source correspondence
- `flag-cohen-lenstra-arxiv.tex` (`arXiv:2403.09909`), Section 5.
## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2403_09909
open Finset Equiv Module YoungDiagram
open _root_.AddCommGroup (yehRankCount nsmulSubgroup nsmulKerSubgroup ulmSubgroup ulmInvariant
  ulmQuotientMk UlmQuotient)
open TauCeti (shapePartition hlB hlPieriCoeff hlCentralizerA stableHallLittlewoodP
  stableHallLittlewoodQ stableHallLittlewoodPBasis stableEsymm principalPsumSpec
  stableSymmetricSubmodule SymmetricFunction)
/-! ### 3. Elementary-Abelian Quotients and Macdonald's Pieri Coefficient -/
section ElementaryQuotients
/-- Number of subgroups $K \le G_\lambda$ with quotient $G_\lambda / K \simeq G_\mu$. -/
@[expose] noncomputable def quotSubgroupCount (p : ℕ) (lam μ : YoungDiagram) : ℕ :=
  Nat.card {K : AddSubgroup (pGroupOfDiagram p lam) //
    Nonempty ((pGroupOfDiagram p lam ⧸ K) ≃+ pGroupOfDiagram p μ)}
/-- Number of elementary-abelian subgroups $H \le G_\rho[p]$ with quotient $G_\rho / H \simeq
G_\lambda$. -/
noncomputable def elemQuotCount (p : ℕ) (ρ lam : YoungDiagram) : ℕ :=
  Nat.card {H : AddSubgroup (pGroupOfDiagram p ρ) //
    (∀ x ∈ H, p • x = 0) ∧ Nonempty ((pGroupOfDiagram p ρ ⧸ H) ≃+ pGroupOfDiagram p lam)}
private lemma Ico_eq_insert_succ {c M : ℕ} (h : c < M) : Ico c M = insert c (Ico (c + 1) M) := by
  ext j; simp only [mem_Ico, mem_insert]; omega
private lemma qBinom_nat_cast_real (p n k : ℕ) :
    ((qBinom p n k : ℕ) : ℝ) = QAnalogue.qBinom (p : ℝ) n k := by
  have heq : ∀ {R : Type} [Semiring R] (q : R) (a b : ℕ), qBinom q a b = QAnalogue.qBinom q a b :=
    fun q a ↦ by induction a with
      | zero => intro b; cases b <;> simp
      | succ a ih => intro b; cases b with
        | zero => simp | succ b => rw [qBinom_succ_succ, QAnalogue.qBinom_succ_succ, ih, ih]
  rw [heq]; exact_mod_cast QAnalogue.map_qBinom (Nat.castRingHom ℝ) p n k
private lemma qBinom_eq_pow_mul_qBinom_inv {F : Type*} [Field F] {q : F} (hq : q ≠ 0)
    {m a : ℕ} (ha : a ≤ m) :
    QAnalogue.qBinom q m a = q ^ (a * (m - a)) * QAnalogue.qBinom q⁻¹ m a := by
  induction m generalizing a with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero ha; simp
  | succ m ih =>
    cases a with
    | zero => simp | succ a =>
      rcases eq_or_lt_of_le ha with heq | hlt
      · obtain rfl : a = m := Nat.succ.inj heq; simp
      · have ha1 : a + 1 ≤ m := Nat.le_of_lt_succ hlt
        rw [QAnalogue.qBinom_succ_succ, ih ha1, ih (Nat.le_of_succ_le ha1),
          QAnalogue.qBinom_succ_succ', mul_add, ← mul_assoc, ← pow_add,
          show a + 1 + (a + 1) * (m - (a + 1)) = (a + 1) * (m + 1 - (a + 1)) by
            rw [show m + 1 - (a + 1) = (m - (a + 1)) + 1 by omega]; ring]
        congr 1; rw [show (a + 1) * (m + 1 - (a + 1)) = a * (m - a) + (m - a) by
            rw [show m + 1 - (a + 1) = m - a by omega]; ring,
          pow_add, mul_assoc, ← mul_assoc (q ^ (m - a)), ← mul_pow, mul_inv_cancel₀ hq,
          one_pow, one_mul]
private lemma card_nsmulSubgroup_eq_mul_pow_yehRankCount (A : Type*) [AddCommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) (c : ℕ) : Nat.card (nsmulSubgroup A (p ^ c)) =
      Nat.card (nsmulSubgroup A (p ^ (c + 1))) * p ^ yehRankCount A p (c + 1) := by
  have hker (m : ℕ) : AddSubgroup.torsionBy A ((p ^ m : ℕ) : ℤ) = nsmulKerSubgroup A (p ^ m) := by
    ext x; rw [AddCommGroup.mem_nsmulKerSubgroup_iff]; exact AddSubgroup.torsionBy.nsmul_iff
  have h1 := AddCommGroup.card_nsmulSubgroup_mul_card_torsionBy A (p ^ c); rw [hker c] at h1
  have h2 := AddCommGroup.card_nsmulSubgroup_mul_card_torsionBy A (p ^ (c + 1))
  rw [hker (c + 1), AddCommGroup.card_nsmulKerSubgroup_pow_eq_mul_pow_yehRankCount A hp
    (Nat.succ_pos c), Nat.succ_sub_one, Nat.succ_eq_add_one] at h2
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos : 0 < Nat.card (nsmulKerSubgroup A (p ^ c)))
    (h1.trans (by rw [← h2]; ring))
private lemma card_nsmulSubgroup_quotient_mul_inf {G : Type*} [AddCommGroup G]
    {p : ℕ} (H : AddSubgroup G) (hH : ∀ x ∈ H, p • x = 0) (c : ℕ) :
    Nat.card (nsmulSubgroup (G ⧸ H) (p ^ c)) * Nat.card ↥(H ⊓ ulmSubgroup G p c) =
      Nat.card (nsmulSubgroup G (p ^ c)) := by
  let π := QuotientAddGroup.mk' H
  let φ : nsmulSubgroup G (p ^ c) →+ nsmulSubgroup (G ⧸ H) (p ^ c) :=
    { toFun := fun x ↦ ⟨π x.1, AddCommGroup.mem_nsmulSubgroup_iff.mpr <|
        (AddCommGroup.mem_nsmulSubgroup_iff.mp x.2).elim fun y hy ↦ ⟨π y, by rw [← map_nsmul, hy]⟩⟩
      map_zero' := Subtype.ext (map_zero π), map_add' := fun x y ↦ Subtype.ext (map_add π x.1 y.1) }
  have hsurj : Function.Surjective φ := fun ⟨q, hq⟩ ↦ by
    obtain ⟨y, hy⟩ := AddCommGroup.mem_nsmulSubgroup_iff.mp hq
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective H y
    exact ⟨⟨p ^ c • g, AddCommGroup.nsmul_mem_nsmulSubgroup _ _⟩,
      Subtype.ext (by change π (p ^ c • g) = q; rw [map_nsmul, hy])⟩
  have hker : φ.ker ≃+ ↥(H ⊓ ulmSubgroup G p c) :=
    { toFun := fun x ↦ ⟨x.1.1, by
        have hxH : x.1.1 ∈ H := (QuotientAddGroup.eq_zero_iff x.1.1).mp (congrArg Subtype.val x.2)
        exact ⟨hxH, AddCommGroup.mem_ulmSubgroup_iff.mpr
          ⟨AddCommGroup.mem_nsmulSubgroup_iff.mp x.1.2, hH _ hxH⟩⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, AddCommGroup.mem_nsmulSubgroup_iff.mpr
        (AddCommGroup.mem_ulmSubgroup_iff.mp y.2.2).1⟩,
        Subtype.ext ((QuotientAddGroup.eq_zero_iff y.1).mpr y.2.1)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
    ← Nat.card_congr hker.toEquiv, ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker]
private lemma yehRankCount_eq_ulmInvariant_add (M : Type*) [AddCommGroup M] [Finite M]
    {p : ℕ} (hp : p.Prime) (c : ℕ) :
    yehRankCount M p (c + 1) = ulmInvariant M p c + yehRankCount M p (c + 2) := by
  have : Fact p.Prime := ⟨hp⟩; let uq := ulmQuotientMk M p c
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup uq.ker
  have h1 := AddCommGroup.card_ulmSubgroup_eq_pow_yehRankCount M hp (Nat.succ_pos c)
  have h2 := AddCommGroup.card_ulmSubgroup_eq_pow_yehRankCount M hp (Nat.succ_pos (c + 1))
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one] at h1 h2
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective uq
      (AddCommGroup.ulmQuotientMk_surjective M p c)).toEquiv,
    Nat.card_congr (⟨fun x ↦ ⟨x.1.1, (AddCommGroup.ulmQuotientMk_eq_zero_iff x.1).mp x.2⟩,
      fun y ↦ ⟨⟨y.1, AddCommGroup.ulmSubgroup_succ_le p c y.2⟩,
        (AddCommGroup.ulmQuotientMk_eq_zero_iff _).mpr y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      uq.ker ≃ ulmSubgroup M p (c + 1)),
    h1, h2, AddCommGroup.card_ulmQuotient_eq_pow_ulmInvariant hp c, ← pow_add] at hlag
  exact Nat.pow_right_injective hp.two_le hlag
private lemma nonempty_addEquiv_iff_yehRankCount_eq {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B] {p : ℕ} (hp : p.Prime) (hA : IsAddPGroup p A) (hB : IsAddPGroup p B) :
    Nonempty (A ≃+ B) ↔ ∀ c : ℕ, yehRankCount A p (c + 1) = yehRankCount B p (c + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun ⟨e⟩ c ↦ AddCommGroup.yehRankCount_congr e p (c + 1), fun h ↦ ?_⟩
  rw [AddCommGroup.nonempty_addEquiv_iff_forall_prime_ulmInvariant_eq]
  intro q k hq; by_cases hqp : q = p
  · subst hqp
    have := yehRankCount_eq_ulmInvariant_add A hp k; have := yehRankCount_eq_ulmInvariant_add B hp k
    have := h k; have : yehRankCount A q (k + 2) = yehRankCount B q (k + 2) := h (k + 1); omega
  · obtain ⟨a, ha⟩ := (IsAddPGroup.iff_card (p := p) (G := A)).mp hA
    obtain ⟨b, hb⟩ := (IsAddPGroup.iff_card (p := p) (G := B)).mp hB
    rw [AddCommGroup.ulmInvariant_eq_zero_of_le_factorization hq
        (by rw [ha, hp.factorization_pow, Finsupp.single_eq_of_ne hqp]; exact Nat.zero_le _),
      AddCommGroup.ulmInvariant_eq_zero_of_le_factorization hq
        (by rw [hb, hp.factorization_pow, Finsupp.single_eq_of_ne hqp]; exact Nat.zero_le _)]
private lemma natCard_flag_subspaces {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (U : ℕ → Submodule F V) (M : ℕ) (hU : Antitone U) (hUM : U M = ⊥)
    (d : ℕ → ℕ) (hdM : d M = 0) (hd_anti : ∀ j < M, d (j + 1) ≤ d j) :
    ∀ r ≤ M, Nat.card {W : Submodule F V //
        W ≤ U (M - r) ∧ ∀ j, M - r ≤ j → j ≤ M → finrank F ↥(W ⊓ U j) = d j} = ∏ j ∈ Ico (M - r) M,
        qBinom (Nat.card F) (finrank F ↥(U j) - finrank F ↥(U (j + 1))) (d j - d (j + 1)) *
        Nat.card F ^ ((finrank F ↥(U (j + 1)) - d (j + 1)) * (d j - d (j + 1))) := by
  have : Finite V := Module.finite_of_finite F; intro r; induction r with
  | zero =>
    intro _; simp only [Nat.sub_zero, Ico_self, prod_empty]
    have : Unique {W : Submodule F V //
        W ≤ U M ∧ ∀ j, M ≤ j → j ≤ M → finrank F ↥(W ⊓ U j) = d j} :=
      ⟨⟨⟨⊥, bot_le, fun j h1 h2 ↦ by obtain rfl := le_antisymm h2 h1; simp [hdM]⟩⟩,
        fun ⟨_, hW, _⟩ ↦ Subtype.ext (le_bot_iff.mp (hUM ▸ hW))⟩
    exact Nat.card_unique
  | succ r ih =>
    intro hr; set c := M - (r + 1); have hc1 : c + 1 = M - r := by omega
    have hcM : c < M := by omega
    let Sc := {W : Submodule F V // W ≤ U c ∧ ∀ j, c ≤ j → j ≤ M → finrank F ↥(W ⊓ U j) = d j}
    let Sc1 := {W : Submodule F V //
      W ≤ U (c + 1) ∧ ∀ j, c + 1 ≤ j → j ≤ M → finrank F ↥(W ⊓ U j) = d j}
    let π : Sc → Sc1 := fun W ↦ ⟨W.1 ⊓ U (c + 1), inf_le_right, fun j h1 h2 ↦ by
      rw [inf_assoc, inf_eq_right.mpr (hU h1)]; exact W.2.2 j (by omega) h2⟩
    have hfiber (W' : Sc1) : Nat.card {W : Sc // π W = W'} =
        qBinom (Nat.card F) (finrank F ↥(U c) - finrank F ↥(U (c + 1))) (d c - d (c + 1)) *
        Nat.card F ^ ((finrank F ↥(U (c + 1)) - d (c + 1)) * (d c - d (c + 1))) := by
      let a : Submodule F ↥(U c) := (U (c + 1)).comap (U c).subtype
      let w : Submodule F ↥(U c) := W'.1.comap (U c).subtype
      have hUc1 : U (c + 1) ≤ U c := hU (Nat.le_succ c); have hw_dim : finrank F w = d (c + 1) :=
        (Submodule.comapSubtypeEquivOfLe (W'.2.1.trans hUc1)).finrank_eq.trans <| by
          have h1 := W'.2.2 (c + 1) le_rfl (by omega); rwa [inf_eq_left.mpr W'.2.1] at h1
      have hstep : {W : Sc // π W = W'} ≃ {b : Submodule F ↥(U c) //
            finrank F b = finrank F w + (d c - d (c + 1)) ∧ b ⊓ a = w} :=
        { toFun := fun ⟨W, hW⟩ ↦ ⟨W.1.comap (U c).subtype,
            ⟨by have h1 := W.2.2 c le_rfl hcM.le; rw [inf_eq_left.mpr W.2.1] at h1
                rw [(Submodule.comapSubtypeEquivOfLe W.2.1).finrank_eq, h1, hw_dim,
                  Nat.add_sub_of_le (hd_anti c hcM)], by
                  rw [← Submodule.comap_inf]
                  exact congrArg (Submodule.comap (U c).subtype) (congrArg Subtype.val hW)⟩⟩
          invFun := fun ⟨b, hb1, hb2⟩ ↦ by
            have hmi : b.map (U c).subtype ⊓ U (c + 1) = W'.1 := by
              have hm := congrArg (Submodule.map (U c).subtype) hb2
              rwa [Submodule.map_inf _ (U c).injective_subtype, Submodule.map_comap_subtype,
                Submodule.map_comap_subtype, inf_eq_right.mpr hUc1,
                inf_eq_right.mpr (W'.2.1.trans hUc1)] at hm
            exact ⟨⟨b.map (U c).subtype, Submodule.map_subtype_le _ _, fun j h1 h2 ↦ by
              rcases eq_or_lt_of_le h1 with rfl | hlt
              · rw [inf_eq_left.mpr (Submodule.map_subtype_le _ _), (Submodule.equivMapOfInjective
                  (U c).subtype (U c).injective_subtype b).symm.finrank_eq, hb1, hw_dim,
                  Nat.add_sub_of_le (hd_anti c hcM)]
              · rw [← inf_eq_right.mpr (hU hlt), ← inf_assoc, hmi]; exact W'.2.2 j hlt h2⟩,
              Subtype.ext hmi⟩,
          left_inv := fun ⟨W, _⟩ ↦ Subtype.ext <| Subtype.ext <| by
            dsimp only; rw [Submodule.map_comap_subtype, inf_eq_right.mpr W.2.1]
          right_inv := fun ⟨b, _, _⟩ ↦ Subtype.ext <|
            Submodule.comap_map_eq_of_injective (U c).injective_subtype b }
      rw [Nat.card_congr hstep,
        Submodule.natCard_finrank_eq_add_and_inf_eq a w (Submodule.comap_mono W'.2.1) _,
        (Submodule.comapSubtypeEquivOfLe hUc1).finrank_eq, hw_dim]
    classical
    have : Fintype Sc1 := Fintype.ofFinite Sc1
    rw [Nat.card_congr (⟨fun W ↦ ⟨π W, ⟨W, rfl⟩⟩, fun p ↦ p.2.1, fun _ ↦ rfl,
        fun ⟨_, ⟨_, h⟩⟩ ↦ by cases h; rfl⟩ : Sc ≃ (W' : Sc1) × {W : Sc // π W = W'}),
      Nat.card_sigma, sum_congr rfl fun W' _ ↦ hfiber W', sum_const, card_univ,
      ← Nat.card_eq_fintype_card, smul_eq_mul, Ico_eq_insert_succ hcM, prod_insert (by simp),
      mul_comm]
    congr 1; simpa [Sc1, hc1] using ih (Nat.le_of_succ_le hr)
private lemma choose_two_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_succ_succ,
      Nat.choose_one_right, ih]; ring
private lemma sum_verticalStrip_exponent {ρ lam : YoungDiagram} (hvs : ρ.IsVerticalStrip lam) :
    let M := ρ.rowLen 0; let a (j : ℕ) : ℕ := ρ.colLen j - lam.colLen j
    let d (j : ℕ) : ℕ := ∑ k ∈ Ico j M, a k
    ((∑ c ∈ range M, ((ρ.colLen (c + 1) - d (c + 1)) * a c +
        a c * (ρ.colLen c - ρ.colLen (c + 1) - a c)) : ℕ) : ℤ) =
      (ρ.rowWeight : ℤ) - (lam.rowWeight : ℤ) - ((ρ.card - lam.card).choose 2 : ℤ) := by
  intro M a d; have hle : lam ≤ ρ := hvs.le
  have hint (c : ℕ) : ρ.colLen (c + 1) ≤ lam.colLen c ∧ lam.colLen c ≤ ρ.colLen c := by
    simpa only [YoungDiagram.rowLen_transpose] using YoungDiagram.interlacedBy_iff.mp
      (YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp hvs) c
  have hd_succ (c : ℕ) (hc : c < M) : d c = a c + d (c + 1) := by
    dsimp [d]; rw [Ico_eq_insert_succ hc, sum_insert (by simp)]
  have hd_le (c : ℕ) (hc : c ≤ M) : d c ≤ ρ.colLen c := by
    have hstep : ∀ r ≤ M, d (M - r) ≤ ρ.colLen (M - r) := fun r ↦ by induction r with
      | zero => intro _; simp [d]
      | succ r ih =>
        intro hr; have hsub : M - (r + 1) + 1 = M - r := by omega
        rw [hd_succ (M - (r + 1)) (by omega), hsub]
        have := ih (Nat.le_of_succ_le hr); have h2 := hint (M - (r + 1))
        rw [hsub] at h2; dsimp [a]; omega
    simpa [Nat.sub_sub_self hc] using hstep (M - c) (Nat.sub_le M c)
  have hd0 : d 0 = ρ.card - lam.card := by
    have hadd : ∑ c ∈ range M, (a c + lam.colLen c) = ∑ c ∈ range M, ρ.colLen c :=
      sum_congr rfl fun c _ ↦ Nat.sub_add_cancel (hint c).2
    rw [sum_add_distrib, show ∑ c ∈ range M, ρ.colLen c = ρ.card by
        simpa [YoungDiagram.card_transpose] using
          (ρ.transpose.card_eq_sum_range_rowLen (N := M) (by simp [M])).symm,
      show ∑ c ∈ range M, lam.colLen c = lam.card by
        simpa [YoungDiagram.card_transpose] using (lam.transpose.card_eq_sum_range_rowLen (N := M)
          (by simpa [M] using YoungDiagram.rowLen_le_of_le hle 0)).symm] at hadd
    dsimp [d]; rw [Nat.Ico_zero_eq_range]; omega
  rw [Nat.cast_sum]
  have hterm (c : ℕ) (hc : c ∈ range M) : (((ρ.colLen (c + 1) - d (c + 1)) * a c +
          a c * (ρ.colLen c - ρ.colLen (c + 1) - a c) : ℕ) : ℤ) =
        (((ρ.colLen c).choose 2 : ℤ) - ((lam.colLen c).choose 2 : ℤ)) -
          (((d c).choose 2 : ℤ) - ((d (c + 1)).choose 2 : ℤ)) := by
    have h1 := hint c; have hc' := mem_range.mp hc
    have hch1 : ((ρ.colLen c).choose 2 : ℤ) = ((lam.colLen c).choose 2 : ℤ) +
        ((a c).choose 2 : ℤ) + (lam.colLen c : ℤ) * (a c : ℤ) := by
      exact_mod_cast (by rw [← Nat.add_sub_of_le h1.2]; exact choose_two_add (lam.colLen c) (a c))
    have hch2 : ((d c).choose 2 : ℤ) = ((a c).choose 2 : ℤ) + ((d (c + 1)).choose 2 : ℤ) +
        (a c : ℤ) * (d (c + 1) : ℤ) := by
      exact_mod_cast (by rw [hd_succ c hc']; exact choose_two_add (a c) (d (c + 1)))
    push_cast [hd_le (c + 1) (Nat.succ_le_of_lt hc'),
      (by dsimp [a]; omega : a c ≤ ρ.colLen c - ρ.colLen (c + 1))]
    rw [Nat.cast_sub (ρ.colLen_anti c (c + 1) (Nat.le_succ c))]
    linear_combination hch2 - hch1 - (a c : ℤ) * (Nat.cast_sub h1.2 : (a c : ℤ) = _)
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_sub_distrib,
    sum_range_sub' (fun c ↦ ((d c).choose 2 : ℤ)) M, show d M = 0 by simp [d], hd0,
    ← Nat.cast_sum, ← Nat.cast_sum, ← YoungDiagram.rowWeight_eq_sum_range_rowLen_zero ρ,
    ← YoungDiagram.rowWeight_eq_sum_choose_colLen (m := M) (YoungDiagram.rowLen_le_of_le hle 0)]
  simp
private def toTorsionSubmodule {A : Type*} [AddCommGroup A] {p : ℕ} [NeZero p]
    [Module (ZMod p) (AddSubgroup.torsionBy A (p : ℤ))]
    (H : AddSubgroup A) : Submodule (ZMod p) (AddSubgroup.torsionBy A (p : ℤ)) where
  toAddSubmonoid := (H.addSubgroupOf (AddSubgroup.torsionBy A (p : ℤ))).toAddSubmonoid
  smul_mem' c _ hx := by
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]; exact (H.addSubgroupOf _).nsmul_mem hx _
private def elemSubgroupEquivSubmodule (A : Type*) [AddCommGroup A] (p : ℕ) [NeZero p]
    [Module (ZMod p) (AddSubgroup.torsionBy A (p : ℤ))] :
    {H : AddSubgroup A // ∀ x ∈ H, p • x = 0} ≃
      Submodule (ZMod p) (AddSubgroup.torsionBy A (p : ℤ)) where
  toFun H := toTorsionSubmodule H.1
  invFun W := ⟨W.toAddSubgroup.map (AddSubgroup.torsionBy A (p : ℤ)).subtype, by
    rintro _ ⟨y, _, rfl⟩; exact AddSubgroup.torsionBy.nsmul_iff.mp y.2⟩
  left_inv := fun ⟨H, hH⟩ ↦ Subtype.ext <| by ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
      fun hx ↦ ⟨⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr (hH x hx)⟩, hx, rfl⟩⟩
  right_inv W := by ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
/-- **Elementary-abelian quotient count equals Macdonald's Pieri coefficient**: for prime $p$ and
Young diagrams $\rho, \lambda$, the number of $H \le G_\rho[p]$ with $G_\rho / H \simeq G_\lambda$
equals $p^{n(\rho) - n(\lambda) - \binom{|\rho| - |\lambda|}{2}} \psi'_{\rho / \lambda}(p^{-1})$
when $\rho / \lambda$ is a vertical strip, and $0$ otherwise. -/
theorem elemQuotCount_eq_hlPieriCoeff (p : ℕ) [Fact p.Prime] (ρ lam : YoungDiagram)
    [Decidable (ρ.IsVerticalStrip lam)] :
    (elemQuotCount p ρ lam : ℝ) = if ρ.IsVerticalStrip lam then
        (p : ℝ) ^ ((ρ.rowWeight : ℤ) - (lam.rowWeight : ℤ) -
          ((ρ.card - lam.card).choose 2 : ℤ)) * hlPieriCoeff ρ lam (p : ℝ)⁻¹ else 0 := by
  have hp : p.Prime := Fact.out; set G := pGroupOfDiagram p ρ
  let V := AddSubgroup.torsionBy G (p : ℤ); have : Module (ZMod p) V :=
    AddCommGroup.zmodModule fun x ↦ Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp x.2)
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  let U : ℕ → Submodule (ZMod p) V := fun c ↦ toTorsionSubmodule (ulmSubgroup G p c)
  have hU_anti : Antitone U := fun _ _ h _ hx ↦ AddCommGroup.ulmSubgroup_antitone G p h hx
  have hU_dim (c : ℕ) : finrank (ZMod p) ↥(U c) = ρ.colLen c := by
    have hc := (Nat.card_congr (⟨fun x ↦ ⟨x.1.1, x.2⟩, fun y ↦ ⟨⟨y.1,
      AddSubgroup.torsionBy.nsmul_iff.mpr (AddCommGroup.mem_ulmSubgroup_iff.mp y.2).2⟩, y.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : ↥(U c) ≃ ulmSubgroup G p c)).trans
      (AddCommGroup.card_ulmSubgroup_eq_pow_yehRankCount G hp (Nat.succ_pos c))
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := ↥(U c)), Nat.card_zmod,
      yehRankCount_pGroupOfDiagram p ρ c] at hc
    exact Nat.pow_right_injective hp.two_le hc
  have hUM : U (ρ.rowLen 0) = ⊥ := Submodule.finrank_eq_zero.mp <| by
    rw [hU_dim, TauCeti.colLen_eq_zero_of_rowLen_le (le_rfl : ρ.rowLen 0 ≤ ρ.rowLen 0)]
  have hquot_iff (H : AddSubgroup G) (hH : ∀ x ∈ H, p • x = 0) :
      Nonempty ((G ⧸ H) ≃+ pGroupOfDiagram p lam) ↔
        ∀ c : ℕ, lam.colLen c + finrank (ZMod p) ↥(toTorsionSubmodule H ⊓ U c) =
          ρ.colLen c + finrank (ZMod p) ↥(toTorsionSubmodule H ⊓ U (c + 1)) := by
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp ⟨Nat.card H, by
      rw [← natCard_pGroupOfDiagram p ρ,
        ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H]⟩
    have hinf_card (c : ℕ) : Nat.card ↥(H ⊓ ulmSubgroup G p c) =
        p ^ finrank (ZMod p) ↥(toTorsionSubmodule H ⊓ U c) := by
      rw [Nat.card_congr (⟨fun x ↦ ⟨⟨x.1, AddSubgroup.torsionBy.nsmul_iff.mpr (hH _ x.2.1)⟩, x.2⟩,
        fun y ↦ ⟨y.1.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        ↥(H ⊓ ulmSubgroup G p c) ≃ ↥(toTorsionSubmodule H ⊓ U c)),
        Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    rw [nonempty_addEquiv_iff_yehRankCount_eq hp (IsAddPGroup.of_card hj)
      (isAddPGroup_pGroupOfDiagram p lam)]
    refine forall_congr' fun c ↦ ?_
    have h1 := card_nsmulSubgroup_quotient_mul_inf H hH c; rw [hinf_card c] at h1
    have h2 := card_nsmulSubgroup_quotient_mul_inf H hH (c + 1); rw [hinf_card (c + 1)] at h2
    have h4 := card_nsmulSubgroup_eq_mul_pow_yehRankCount G hp c
    rw [yehRankCount_pGroupOfDiagram p ρ c] at h4
    have hpow : yehRankCount (G ⧸ H) p (c + 1) + finrank (ZMod p) ↥(toTorsionSubmodule H ⊓ U c) =
        finrank (ZMod p) ↥(toTorsionSubmodule H ⊓ U (c + 1)) + ρ.colLen c :=
      Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left
        (Nat.card_pos (α := nsmulSubgroup (G ⧸ H) (p ^ (c + 1)))) (by
          dsimp only; rw [pow_add p (yehRankCount (G ⧸ H) p (c + 1)), ← mul_assoc,
            ← card_nsmulSubgroup_eq_mul_pow_yehRankCount (G ⧸ H) hp c, h1, h4, ← h2,
            pow_add p (finrank (ZMod p) ↥(toTorsionSubmodule H ⊓ U (c + 1)))]; ring))
    rw [yehRankCount_pGroupOfDiagram p lam c]; omega
  let eAll := elemSubgroupEquivSubmodule G p
  let eSub : {H : AddSubgroup G // (∀ x ∈ H, p • x = 0) ∧
        Nonempty ((G ⧸ H) ≃+ pGroupOfDiagram p lam)} ≃
      {W : Submodule (ZMod p) V // ∀ c : ℕ, lam.colLen c + finrank (ZMod p) ↥(W ⊓ U c) =
        ρ.colLen c + finrank (ZMod p) ↥(W ⊓ U (c + 1))} :=
    { toFun := fun ⟨H, hH, hQ⟩ ↦ ⟨eAll ⟨H, hH⟩, (hquot_iff H hH).mp hQ⟩
      invFun := fun ⟨W, hW⟩ ↦ ⟨(eAll.symm W).1, (eAll.symm W).2, (hquot_iff _ (eAll.symm W).2).mpr
        (by rw [show toTorsionSubmodule (eAll.symm W).1 = W from
          eAll.apply_symm_apply W]; exact hW)⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨W, _⟩ ↦ Subtype.ext (eAll.apply_symm_apply W) }
  by_cases hvs : ρ.IsVerticalStrip lam
  · rw [ite_eq_left hvs]; set M := ρ.rowLen 0
    let a (j : ℕ) : ℕ := ρ.colLen j - lam.colLen j; let d (j : ℕ) : ℕ := ∑ k ∈ Ico j M, a k
    have hint (c : ℕ) : ρ.colLen (c + 1) ≤ lam.colLen c ∧ lam.colLen c ≤ ρ.colLen c := by
      simpa only [YoungDiagram.rowLen_transpose] using YoungDiagram.interlacedBy_iff.mp
        (YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp hvs) c
    have hd_succ (c : ℕ) (hc : c < M) : d c = a c + d (c + 1) := by
      dsimp [d]; rw [Ico_eq_insert_succ hc, sum_insert (by simp)]
    have hcond_iff (W : Submodule (ZMod p) V) :
        (∀ c : ℕ, lam.colLen c + finrank (ZMod p) ↥(W ⊓ U c) =
            ρ.colLen c + finrank (ZMod p) ↥(W ⊓ U (c + 1))) ↔
          (W ≤ U 0 ∧ ∀ j, 0 ≤ j → j ≤ M → finrank (ZMod p) ↥(W ⊓ U j) = d j) := by
      refine ⟨fun h ↦ ⟨fun x _ ↦ by simp [U, toTorsionSubmodule,
          AddCommGroup.ulmSubgroup_zero_right, V], fun j _ hjM ↦ ?_⟩, fun ⟨_, h⟩ c ↦ ?_⟩
      · have hdown : ∀ r ≤ M, finrank (ZMod p) ↥(W ⊓ U (M - r)) = d (M - r) := fun r ↦ by
          induction r with
          | zero => intro _; simp [hUM, d]
          | succ r ih =>
            intro hr; have hsub : M - (r + 1) + 1 = M - r := by omega
            have h1 := h (M - (r + 1)); rw [hsub, ih (Nat.le_of_succ_le hr)] at h1
            have h3 := hd_succ (M - (r + 1)) (by omega); rw [hsub] at h3
            have := (hint (M - (r + 1))).2; dsimp [a] at h3; omega
        rw [← Nat.sub_sub_self hjM]; exact hdown (M - j) (Nat.sub_le M j)
      · by_cases hc : c < M
        · rw [h c (Nat.zero_le c) hc.le, h (c + 1) (Nat.zero_le _) hc, hd_succ c hc]
          have := (hint c).2; dsimp [a]; omega
        · have hMc : M ≤ c := not_lt.mp hc; have hρc : ρ.colLen c = 0 :=
            TauCeti.colLen_eq_zero_of_rowLen_le hMc
          rw [le_bot_iff.mp ((hU_anti hMc).trans hUM.le),
            le_bot_iff.mp ((hU_anti (by omega : M ≤ c + 1)).trans hUM.le), hρc,
            Nat.eq_zero_of_le_zero ((YoungDiagram.colLen_le_of_le hvs.le c).trans hρc.le)]
    have hflag := natCard_flag_subspaces U M hU_anti hUM d (by simp [d])
      (fun j hj ↦ by rw [hd_succ j hj]; omega) M le_rfl
    rw [Nat.sub_self, Nat.card_zmod, Nat.Ico_zero_eq_range] at hflag
    rw [elemQuotCount, Nat.card_congr eSub, Nat.card_congr (Equiv.subtypeEquivRight hcond_iff),
      hflag, Nat.cast_prod, show ∏ x ∈ range M, ((qBinom p (finrank (ZMod p) ↥(U x) -
          finrank (ZMod p) ↥(U (x + 1))) (d x - d (x + 1)) *
        p ^ ((finrank (ZMod p) ↥(U (x + 1)) - d (x + 1)) * (d x - d (x + 1))) : ℕ) : ℝ) =
      ∏ c ∈ range M, ((p : ℝ) ^ ((ρ.colLen (c + 1) - d (c + 1)) * a c +
          a c * (ρ.colLen c - ρ.colLen (c + 1) - a c)) *
        QAnalogue.qBinom (p : ℝ)⁻¹ (ρ.colLen c - ρ.colLen (c + 1)) (a c)) from
      prod_congr rfl fun c hc ↦ by
        rw [Nat.cast_mul, Nat.cast_pow, hU_dim c, hU_dim (c + 1), hd_succ c (mem_range.mp hc),
          Nat.add_sub_cancel, qBinom_nat_cast_real,
          qBinom_eq_pow_mul_qBinom_inv (Nat.cast_ne_zero.mpr hp.ne_zero)
            (by have := hint c; dsimp [a]; omega), pow_add]; ring,
      prod_mul_distrib, prod_pow_eq_pow_sum,
      ← zpow_natCast (p : ℝ) (∑ c ∈ range M, ((ρ.colLen (c + 1) - d (c + 1)) * a c +
        a c * (ρ.colLen c - ρ.colLen (c + 1) - a c))),
      sum_verticalStrip_exponent hvs, TauCeti.hlPieriCoeff_def]
  · rw [ite_eq_right hvs, elemQuotCount, Nat.card_congr eSub, @Nat.card_of_isEmpty _ ⟨fun ⟨W, hW⟩ ↦
      hvs <| YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mpr <|
      YoungDiagram.interlacedBy_iff.mpr fun c ↦ by
        simp only [YoungDiagram.rowLen_transpose]
        have hUle : U (c + 1) ≤ U c := hU_anti (Nat.le_add_right c 1)
        have hmono := Submodule.finrank_mono (inf_le_inf_left W hUle)
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ U c) (U (c + 1))
        have hdim_sup : finrank (ZMod p) ↥((W ⊓ U c) ⊔ U (c + 1)) ≤ ρ.colLen c :=
          (Submodule.finrank_mono (sup_le inf_le_right hUle)).trans_eq (hU_dim c)
        rw [inf_assoc, inf_eq_right.mpr hUle, hU_dim (c + 1)] at hsup; have := hW c; omega⟩,
      Nat.cast_zero]
end ElementaryQuotients
/-! ### 4. Skew Hall--Littlewood Functions and Quotient Subgroup Counts -/
section SkewHallLittlewood
private lemma stableHallLittlewoodP_zero {R : Type*} [CommRing R] (μ : (0 : ℕ).Partition) (t : R) :
    stableHallLittlewoodP R μ t = TauCeti.stableSymmetricOne R := by
  rw [Subsingleton.elim μ (TauCeti.Nat.Partition.ones 0), TauCeti.stableHallLittlewoodP_ones,
    TauCeti.stableEsymm_zero]
private lemma stableHallLittlewoodQ_zero {R : Type*} [CommRing R] (μ : (0 : ℕ).Partition) (t : R) :
    stableHallLittlewoodQ R μ t = TauCeti.stableSymmetricOne R := by
  have hbot : ofPartition μ = ⊥ :=
    YoungDiagram.ext (Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition μ))
  rw [TauCeti.stableHallLittlewoodQ_def, hbot, TauCeti.hlB_bot, one_smul,
    stableHallLittlewoodP_zero]
private lemma of_stableHallLittlewoodP_cast {R : Type*} [CommRing R] {d m : ℕ} (h : d = m)
    (ν : d.Partition) (t : R) :
    (DirectSum.of _ d (stableHallLittlewoodP R ν t) : SymmetricFunction R) =
      DirectSum.of _ m (stableHallLittlewoodP R (h ▸ ν) t) := by cases h; rfl
/-- Hall--Littlewood structure constant $f^\lambda_{\mu,\nu}(t)$ in $P_\mu(t) P_\nu(t) =
\sum_\lambda f^\lambda_{\mu,\nu}(t) P_\lambda(t)$. -/
noncomputable def hlStructConst (R : Type*) [CommRing R] (t : R) {d₁ d₂ : ℕ}
    (μ : d₁.Partition) (ν : d₂.Partition) (lam : (d₁ + d₂).Partition) : R :=
  (stableHallLittlewoodPBasis R (d₁ + d₂) t).repr (TauCeti.stableSymmetricMul R d₁ d₂
      (stableHallLittlewoodP R μ t) (stableHallLittlewoodP R ν t)) lam
/-- Expansion of $P_\mu(t) P_\nu(t)$ in the Hall--Littlewood $P$-basis via `hlStructConst`. -/
theorem of_stableHallLittlewoodP_mul_of_stableHallLittlewoodP (R : Type*) [CommRing R] (t : R)
    {d₁ d₂ : ℕ} (μ : d₁.Partition) (ν : d₂.Partition) :
    (DirectSum.of _ d₁ (stableHallLittlewoodP R μ t) : SymmetricFunction R) *
        DirectSum.of _ d₂ (stableHallLittlewoodP R ν t) = DirectSum.of _ (d₁ + d₂)
        (∑ lam : (d₁ + d₂).Partition,
          hlStructConst R t μ ν lam • stableHallLittlewoodP R lam t) := by
  rw [DirectSum.of_mul_of, TauCeti.gMul_mul_stableSymmetricSubmodule]; congr 1
  simpa only [hlStructConst, TauCeti.stableHallLittlewoodPBasis_apply] using
    ((stableHallLittlewoodPBasis R (d₁ + d₂) t).sum_repr _).symm
/-- Skew dual Hall--Littlewood function $Q_{\lambda/\mu}(t) = \sum_\nu f^\lambda_{\mu,\nu}(t)
Q_\nu(t)$ for $|\mu| \le |\lambda|$, else $0$. -/
noncomputable def skewHallLittlewoodQ (R : Type*) [CommRing R] (t : R) (lam μ : YoungDiagram) :
    stableSymmetricSubmodule R (lam.card - μ.card) := if h : μ.card ≤ lam.card then
    ∑ ν : (lam.card - μ.card).Partition, hlStructConst R t (shapePartition μ) ν
        ((Nat.add_sub_of_le h).symm ▸ shapePartition lam) • stableHallLittlewoodQ R ν t else 0
/-- Skew Hall--Littlewood symmetric function $P_{\lambda/\mu}(t) = (b_\mu(t) / b_\lambda(t))
Q_{\lambda/\mu}(t)$. -/
noncomputable def skewHallLittlewoodP (F : Type*) [Field F] (t : F) (lam μ : YoungDiagram) :
    stableSymmetricSubmodule F (lam.card - μ.card) :=
  (hlB μ t / hlB lam t) • skewHallLittlewoodQ F t lam μ
/-- Infinite principal specialization $P_{\lambda/\mu}(z p^{-1}, z p^{-2}, \dots; p^{-1}) =
\mathbf{1}_{|\mu| \le |\lambda|} z^{|\lambda|-|\mu|} P_{\lambda/\mu}(p^{-1}, \dots; p^{-1})$. -/
noncomputable def skewHallLittlewoodPEval (p : ℕ) (lam μ : YoungDiagram) (z : ℝ) : ℝ :=
  if μ.card ≤ lam.card then z ^ (lam.card - μ.card) * principalPsumSpec ℝ (p : ℝ)
        (DirectSum.of _ (lam.card - μ.card) (skewHallLittlewoodP ℝ (p : ℝ)⁻¹ lam μ)) else 0
private lemma hlStructConst_zero_left {R : Type*} [CommRing R] (t : R) {d₀ d : ℕ} (hd₀ : d₀ = 0)
    (μ₀ : d₀.Partition) (ν lam : d.Partition) (h : d₀ + d = d) :
    hlStructConst R t μ₀ ν (h.symm ▸ lam) = if ν = lam then 1 else 0 := by
  subst hd₀; have hmul : (DirectSum.of _ (0 + d) (TauCeti.stableSymmetricMul R 0 d
        (stableHallLittlewoodP R μ₀ t) (stableHallLittlewoodP R ν t)) : SymmetricFunction R) =
      DirectSum.of _ (0 + d) (stableHallLittlewoodP R (h.symm ▸ ν) t) := by
    rw [← TauCeti.gMul_mul_stableSymmetricSubmodule, ← DirectSum.of_mul_of,
      stableHallLittlewoodP_zero, SymmetricFunction.of_stableSymmetricOne, one_mul]
    exact of_stableHallLittlewoodP_cast h.symm ν t
  rw [hlStructConst, DirectSum.of_injective _ hmul,
    TauCeti.stableHallLittlewoodPBasis_repr_stableHallLittlewoodP, Finsupp.single_apply]
  exact if_congr ⟨fun he ↦ YoungDiagram.ofPartition_injective
    (((ofPartition_cast h.symm ν).symm.trans (congrArg ofPartition he)).trans
      (ofPartition_cast h.symm lam)),
    fun he ↦ by subst he; rfl⟩ rfl rfl
private lemma hlStructConst_zero_right {R : Type*} [CommRing R] (t : R) {d : ℕ}
    (μ lam : d.Partition) (ν₀ : (0 : ℕ).Partition) :
    hlStructConst R t μ ν₀ lam = if μ = lam then 1 else 0 := by
  have hmul : (DirectSum.of _ (d + 0) (TauCeti.stableSymmetricMul R d 0
        (stableHallLittlewoodP R μ t) (stableHallLittlewoodP R ν₀ t)) : SymmetricFunction R) =
      DirectSum.of _ d (stableHallLittlewoodP R μ t) := by
    rw [← TauCeti.gMul_mul_stableSymmetricSubmodule, ← DirectSum.of_mul_of,
      stableHallLittlewoodP_zero, SymmetricFunction.of_stableSymmetricOne, mul_one]
  rw [hlStructConst, DirectSum.of_injective d hmul,
    TauCeti.stableHallLittlewoodPBasis_repr_stableHallLittlewoodP, Finsupp.single_apply]
/-- For $\mu = \emptyset$, $Q_{\lambda/\emptyset}(t) = Q_\lambda(t)$. -/
theorem skewHallLittlewoodQ_bot (R : Type*) [CommRing R] (t : R) (lam : YoungDiagram) :
    skewHallLittlewoodQ R t lam ⊥ = stableHallLittlewoodQ R (shapePartition lam) t := by
  classical
  have hgen : ∀ (d₀ d₁ : ℕ) (_ : d₀ = 0) (h1 : d₁ = lam.card) (μ₀ : d₀.Partition)
      (hadd : d₀ + d₁ = lam.card),
      (∑ ν : d₁.Partition, hlStructConst R t μ₀ ν (hadd.symm ▸ shapePartition lam) •
          stableHallLittlewoodQ R ν t) = h1 ▸ stableHallLittlewoodQ R (shapePartition lam) t := by
    rintro d₀ d₁ rfl rfl μ₀ hadd
    simp [hlStructConst_zero_left t rfl μ₀ _ (shapePartition lam) hadd]
  have h0 : (⊥ : YoungDiagram).card ≤ lam.card := Nat.zero_le lam.card
  exact (dite_eq_left h0).trans (hgen (⊥ : YoungDiagram).card
    (lam.card - (⊥ : YoungDiagram).card) rfl rfl (shapePartition ⊥) (Nat.add_sub_of_le h0))
/-- For $\mu = \emptyset$, $P_{\lambda/\emptyset}(t) = P_\lambda(t)$ when $b_\lambda(t) \ne 0$. -/
theorem skewHallLittlewoodP_bot (F : Type*) [Field F] {t : F} (lam : YoungDiagram)
    (hB : hlB lam t ≠ 0) : skewHallLittlewoodP F t lam ⊥ =
      stableHallLittlewoodP F (shapePartition lam) t := by
  refine (congrArg ((hlB ⊥ t / hlB lam t) • ·) (skewHallLittlewoodQ_bot F t lam)).trans ?_
  change (hlB ⊥ t / hlB lam t) • stableHallLittlewoodQ F (shapePartition lam) t = _
  rw [TauCeti.hlB_bot, TauCeti.stableHallLittlewoodQ_def, TauCeti.ofPartition_shapePartition,
    smul_smul, one_div_mul_cancel hB, one_smul]
private lemma qBinom_theorem {R : Type*} [CommRing R] (q x : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), x ^ k * q ^ k.choose 2 * QAnalogue.qBinom q n k =
      ∏ j ∈ range n, (1 + x * q ^ j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← ih, mul_add, mul_one, sum_mul, sum_range_succ',
      show ∑ k ∈ range (n + 1), x ^ (k + 1) * q ^ (k + 1).choose 2 *
          QAnalogue.qBinom q (n + 1) (k + 1) =
        (∑ k ∈ range (n + 1), x ^ (k + 1) * q ^ (k + 1).choose 2 * QAnalogue.qBinom q n (k + 1)) +
        ∑ k ∈ range (n + 1), x ^ k * q ^ k.choose 2 * QAnalogue.qBinom q n k * (x * q ^ n) by
      rw [← sum_add_distrib]; refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      have hexp : k.choose 2 + n = (k + 1).choose 2 + (n - k) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
        change k.choose 2 + n = k + k.choose 2 + (n - k); omega
      rw [QAnalogue.qBinom_succ_succ', mul_add]; congr 1
      calc _ = x ^ (k + 1) * q ^ ((k + 1).choose 2 + (n - k)) * QAnalogue.qBinom q n k := by
            rw [pow_add]; ring
        _ = _ := by rw [← hexp, pow_succ, pow_add]; ring]
    have hhead : (∑ k ∈ range (n + 1), x ^ (k + 1) * q ^ (k + 1).choose 2 *
          QAnalogue.qBinom q n (k + 1)) + 1 =
        ∑ k ∈ range (n + 1), x ^ k * q ^ k.choose 2 * QAnalogue.qBinom q n k := by
      rw [sum_range_succ, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
        mul_zero, add_zero, sum_range_succ']; simp
    simp only [pow_zero, QAnalogue.qBinom_zero_right, mul_one, show Nat.choose 0 2 = 0 from rfl]
    linear_combination hhead
private lemma sum_elemSubgroups_neg_one_pow {A : Type*} [AddCommGroup A] [Finite A]
    {p : ℕ} [Fact p.Prime] [Fintype {H : AddSubgroup A // ∀ x ∈ H, p • x = 0}]
    (hAp : IsAddPGroup p A) (hA : 1 < Nat.card A) :
    ∑ H : {H : AddSubgroup A // ∀ x ∈ H, p • x = 0}, (-1 : ℝ) ^ (Nat.card H.1).factorization p *
        (p : ℝ) ^ (((Nat.card H.1).factorization p).choose 2) = 0 := by
  classical
  have hp : p.Prime := Fact.out; let V := AddSubgroup.torsionBy A (p : ℤ)
  have : Module (ZMod p) V :=
    AddCommGroup.zmodModule fun x ↦ Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp x.2)
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have : Fintype (Submodule (ZMod p) V) := Fintype.ofFinite _
  let e := elemSubgroupEquivSubmodule A p; have hVpos : 0 < finrank (ZMod p) V := by
    obtain ⟨k, hk⟩ := (IsAddPGroup.iff_card (p := p) (G := A)).mp hAp
    have hk0 : 0 < k := by by_contra h0; rw [Nat.le_zero.mp (not_lt.mp h0), pow_zero] at hk; omega
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p (hk ▸ dvd_pow_self p hk0.ne')
    exact Module.finrank_pos_iff.mpr ⟨⟨⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr
      (by rw [← hx, addOrderOf_nsmul_eq_zero])⟩, 0, fun h ↦ by
      rw [show x = 0 from congrArg Subtype.val h, addOrderOf_zero] at hx; exact hp.ne_one hx.symm⟩⟩
  rw [Fintype.sum_equiv e _ (fun W : Submodule (ZMod p) V ↦
      (-1 : ℝ) ^ finrank (ZMod p) W * (p : ℝ) ^ (finrank (ZMod p) W).choose 2) (fun H ↦ by
        rw [Nat.card_congr (⟨fun x ↦ ⟨⟨x.1, AddSubgroup.torsionBy.nsmul_iff.mpr (H.2 _ x.2)⟩, x.2⟩,
          fun y ↦ ⟨y.1.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ : ↥H.1 ≃ ↥(e H)),
          Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod,
          hp.factorization_pow, Finsupp.single_eq_same]),
    ← sum_fiberwise_of_maps_to (g := fun W : Submodule (ZMod p) V ↦ finrank (ZMod p) W)
      (t := range (finrank (ZMod p) V + 1))
      (fun W _ ↦ mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le W))),
    sum_congr rfl fun k _ ↦ by
      rw [sum_congr rfl fun W hW ↦ by rw [(mem_filter.mp hW).2], sum_const, nsmul_eq_mul,
        ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Submodule.natCard_finrank_eq k,
        Nat.card_zmod, qBinom_nat_cast_real, mul_comm], qBinom_theorem]
  exact prod_eq_zero (mem_range.mpr hVpos) (by simp)
private lemma of_stableEsymm_mul_of_stableHallLittlewoodP_cast {R : Type*} [CommRing R]
    {n r m : ℕ} (h : n + r = m) (ν : n.Partition) (t : R)
    [DecidablePred fun μ : m.Partition ↦ (ofPartition μ).IsVerticalStrip (ofPartition ν)] :
    (DirectSum.of _ r (stableEsymm R r) : SymmetricFunction R) *
        DirectSum.of _ n (stableHallLittlewoodP R ν t) =
      DirectSum.of _ m (∑ μ : m.Partition with (ofPartition μ).IsVerticalStrip (ofPartition ν),
        hlPieriCoeff (ofPartition μ) (ofPartition ν) t • stableHallLittlewoodP R μ t) := by
  cases h; exact TauCeti.of_stableEsymm_mul_of_stableHallLittlewoodP R ν r t
private lemma of_stableHallLittlewoodP_mul_cast {R : Type*} [CommRing R] (t : R)
    {d₁ d₂ m : ℕ} (h : d₁ + d₂ = m) (μ : d₁.Partition) (ν : d₂.Partition) :
    (DirectSum.of _ d₁ (stableHallLittlewoodP R μ t) : SymmetricFunction R) *
        DirectSum.of _ d₂ (stableHallLittlewoodP R ν t) = DirectSum.of _ m (∑ lam : m.Partition,
        hlStructConst R t μ ν (h.symm ▸ lam) • stableHallLittlewoodP R lam t) := by
  cases h; exact of_stableHallLittlewoodP_mul_of_stableHallLittlewoodP R t μ ν
private noncomputable def elemSubgroupByQuotientEquiv (p : ℕ) [Fact p.Prime] (D : YoungDiagram)
    {r : ℕ} (hr : r ≤ D.card) : {H : AddSubgroup (pGroupOfDiagram p D) //
        (∀ x ∈ H, p • x = 0) ∧ (Nat.card H).factorization p = r} ≃ Σ lam : (D.card - r).Partition,
        {H : AddSubgroup (pGroupOfDiagram p D) // (∀ x ∈ H, p • x = 0) ∧
          Nonempty ((pGroupOfDiagram p D ⧸ H) ≃+ pGroupOfDiagram p (ofPartition lam))} :=
  have hp : p.Prime := Fact.out; have : Finite (pGroupOfDiagram p D) := finite_pGroupOfDiagram p D
  have hQc (H : AddSubgroup (pGroupOfDiagram p D)) (hfac : (Nat.card H).factorization p = r) :
      Nat.card (pGroupOfDiagram p D ⧸ H) = p ^ (D.card - r) := by
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    rw [natCard_pGroupOfDiagram] at hlag
    obtain ⟨a, ha, hHc⟩ := (Nat.dvd_prime_pow hp).mp ⟨Nat.card (pGroupOfDiagram p D ⧸ H),
      by rw [mul_comm, ← hlag]⟩
    obtain rfl : a = r := by rwa [hHc, hp.factorization_pow, Finsupp.single_eq_same] at hfac
    have hHc' : Nat.card ↥H = p ^ a := hHc; exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a)
      (by rw [← pow_add, Nat.add_sub_of_le ha, hlag, hHc', mul_comm])
  { toFun := fun ⟨H, hH, hfac⟩ ↦
      have hQp : IsAddPGroup p (pGroupOfDiagram p D ⧸ H) := IsAddPGroup.of_card (hQc H hfac)
      have hEc : (existsUnique_diagram_nonempty_addEquiv p
          (pGroupOfDiagram p D ⧸ H) hQp).choose.card = D.card - r :=
        Nat.pow_right_injective hp.two_le <| by
          dsimp only; rw [← natCard_pGroupOfDiagram p _, ← Nat.card_congr
            (existsUnique_diagram_nonempty_addEquiv p (pGroupOfDiagram p D ⧸ H)
              hQp).choose_spec.1.some.toEquiv, hQc H hfac]
      ⟨hEc ▸ shapePartition _, ⟨H, hH, by
        rw [ofPartition_cast, TauCeti.ofPartition_shapePartition]
        exact (existsUnique_diagram_nonempty_addEquiv p _ hQp).choose_spec.1⟩⟩
    , invFun := fun ⟨lam, H, hH, hQ⟩ ↦ ⟨H, hH, by
      have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
      rw [natCard_pGroupOfDiagram, Nat.card_congr hQ.some.toEquiv, natCard_pGroupOfDiagram,
        YoungDiagram.card_ofPartition] at hlag
      have hHc : Nat.card H = p ^ r := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) <| by
        rw [← hlag, ← pow_add, Nat.sub_add_cancel hr]
      rw [hHc, hp.factorization_pow, Finsupp.single_eq_same]⟩,
    left_inv := fun ⟨_, _, _⟩ ↦ rfl,
    right_inv := fun ⟨lam, H, _, hQ⟩ ↦ by
      have hQp : IsAddPGroup p (pGroupOfDiagram p D ⧸ H) := IsAddPGroup.of_card <| by
        rw [Nat.card_congr hQ.some.toEquiv, natCard_pGroupOfDiagram, YoungDiagram.card_ofPartition]
      let E := (existsUnique_diagram_nonempty_addEquiv p (pGroupOfDiagram p D ⧸ H) hQp).choose
      have hEc : E.card = D.card - r := Nat.pow_right_injective hp.two_le <| by
        dsimp only; rw [← natCard_pGroupOfDiagram p E, ← Nat.card_congr
          ((existsUnique_diagram_nonempty_addEquiv p
            (pGroupOfDiagram p D ⧸ H) hQp).choose_spec.1.some.toEquiv),
          Nat.card_congr hQ.some.toEquiv, natCard_pGroupOfDiagram, YoungDiagram.card_ofPartition]
      have hlam : hEc ▸ shapePartition E = lam := YoungDiagram.ofPartition_injective <| by
        rw [ofPartition_cast, TauCeti.ofPartition_shapePartition]
        exact ((existsUnique_diagram_nonempty_addEquiv p _ hQp).choose_spec.2 _ hQ).symm
      cases hlam; rfl }
private lemma card_quotSubgroup_congr {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (e : A ≃+ B) : Nat.card {K : AddSubgroup A // Nonempty ((A ⧸ K) ≃+ C)} =
      Nat.card {L : AddSubgroup B // Nonempty ((B ⧸ L) ≃+ C)} := by
  have hrange : e.toAddMonoidHom.range = ⊤ := AddMonoidHom.range_eq_top.mpr e.surjective
  exact Nat.card_congr
    { toFun := fun ⟨K, hK⟩ ↦ ⟨K.map e.toAddMonoidHom,
        hK.map fun f ↦ (QuotientAddGroup.congr K (K.map e.toAddMonoidHom) e rfl).symm.trans f⟩
      invFun := fun ⟨L, hL⟩ ↦ ⟨L.comap e.toAddMonoidHom,
        hL.map fun f ↦ (QuotientAddGroup.congr (L.comap e.toAddMonoidHom) L e
          (AddSubgroup.map_comap_eq_self (hrange ▸ le_top))).trans f⟩
      left_inv := fun ⟨K, _⟩ ↦ Subtype.ext
        (AddSubgroup.comap_map_eq_self_of_injective (f := e.toAddMonoidHom) e.injective K)
      right_inv := fun ⟨L, _⟩ ↦ Subtype.ext (AddSubgroup.map_comap_eq_self (hrange ▸ le_top)) }
private lemma quotSubgroupCount_eq_zero_of_lt (p : ℕ) [Fact p.Prime] {lam μ : YoungDiagram}
    (hlt : lam.card < μ.card) : quotSubgroupCount p lam μ = 0 := by
  have hp : p.Prime := Fact.out; have : Finite (pGroupOfDiagram p lam) := by infer_instance
  have : IsEmpty {K : AddSubgroup (pGroupOfDiagram p lam) //
      Nonempty ((pGroupOfDiagram p lam ⧸ K) ≃+ pGroupOfDiagram p μ)} := ⟨fun ⟨K, ⟨e⟩⟩ ↦ by
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
    rw [natCard_pGroupOfDiagram, Nat.card_congr e.toEquiv, natCard_pGroupOfDiagram] at hlag
    exact absurd ((Nat.pow_le_pow_iff_right hp.one_lt).mp
      (hlag ▸ Nat.le_mul_of_pos_right _ Nat.card_pos)) (not_le.mpr hlt)⟩
  exact Nat.card_of_isEmpty
private lemma quotSubgroupCount_bot (p : ℕ) [Fact p.Prime] (lam : YoungDiagram) :
    quotSubgroupCount p lam ⊥ = 1 := by
  have : Subsingleton (pGroupOfDiagram p ⊥) :=
    (Nat.card_eq_one_iff_unique.mp (by rw [natCard_pGroupOfDiagram]; simp)).1
  have : Subsingleton (pGroupOfDiagram p lam ⧸ (⊤ : AddSubgroup (pGroupOfDiagram p lam))) :=
    ⟨Quotient.ind₂ fun _ _ ↦ QuotientAddGroup.eq.mpr trivial⟩
  have : Unique {K : AddSubgroup (pGroupOfDiagram p lam) //
      Nonempty ((pGroupOfDiagram p lam ⧸ K) ≃+ pGroupOfDiagram p ⊥)} :=
    { default := ⟨⊤, ⟨{ toEquiv := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _,
        fun _ ↦ Subsingleton.elim _ _⟩, map_add' := fun _ _ ↦ Subsingleton.elim _ _ }⟩⟩
      uniq := fun ⟨K, ⟨e⟩⟩ ↦ Subtype.ext <| eq_top_iff.mpr fun x _ ↦
        (QuotientAddGroup.eq_zero_iff x).mp (e.injective (Subsingleton.elim _ _)) }
  exact Nat.card_unique
private lemma sum_elemQuotCount_mul_quotSubgroupCount_eq_zero (p : ℕ) [Fact p.Prime]
    {ρ μ : YoungDiagram} (h : μ.card < ρ.card) :
    ∑ r ∈ range (ρ.card - μ.card + 1), (-1 : ℝ) ^ r * (p : ℝ) ^ r.choose 2 *
      ∑ lam : (ρ.card - r).Partition,
        (elemQuotCount p ρ (ofPartition lam) : ℝ) * (quotSubgroupCount p (ofPartition lam) μ : ℝ) =
      0 := by
  classical
  have hp : p.Prime := Fact.out; set m := ρ.card - μ.card; set G := pGroupOfDiagram p ρ
  have : Finite G := finite_pGroupOfDiagram p ρ
  let Pair := {HK : AddSubgroup G × AddSubgroup G //
    HK.1 ≤ HK.2 ∧ (∀ x ∈ HK.1, p • x = 0) ∧ Nonempty ((G ⧸ HK.2) ≃+ pGroupOfDiagram p μ)}
  let Ks := {K : AddSubgroup G // Nonempty ((G ⧸ K) ≃+ pGroupOfDiagram p μ)}
  let Hs := {H : AddSubgroup G // (∀ x ∈ H, p • x = 0) ∧ (Nat.card H).factorization p ≤ m}
  have : Fintype Pair := Fintype.ofFinite _; have : Fintype Ks := Fintype.ofFinite _
  have : Fintype Hs := Fintype.ofFinite _; let w (H : AddSubgroup G) : ℝ :=
    (-1 : ℝ) ^ (Nat.card H).factorization p * (p : ℝ) ^ (((Nat.card H).factorization p).choose 2)
  have hKcard (K : AddSubgroup G) (eK : (G ⧸ K) ≃+ pGroupOfDiagram p μ) : Nat.card K = p ^ m := by
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
    rw [natCard_pGroupOfDiagram, Nat.card_congr eK.toEquiv, natCard_pGroupOfDiagram] at hlag
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos μ.card)
      (by rw [← hlag, ← pow_add, Nat.add_sub_of_le h.le])
  have hHcard {H K : AddSubgroup G} (hHK : H ≤ K) : Nat.card H = Nat.card (H.addSubgroupOf K) :=
    Nat.card_congr ⟨fun x ↦ ⟨⟨x.1, hHK x.2⟩, x.2⟩, fun y ↦ ⟨y.1.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let ePairK : Pair ≃ Σ K : Ks, {H' : AddSubgroup K.1 // ∀ x ∈ H', p • x = 0} :=
    { toFun := fun ⟨⟨H, K⟩, _, hH, hK⟩ ↦
        ⟨⟨K, hK⟩, ⟨H.addSubgroupOf K, fun x hx ↦ Subtype.ext (hH x.1 hx)⟩⟩
      invFun := fun ⟨⟨K, hK⟩, ⟨H', hH'⟩⟩ ↦ ⟨⟨H'.map K.subtype, K⟩,
        by rintro _ ⟨y, _, rfl⟩; exact y.2,
        by rintro _ ⟨y, hy, rfl⟩; exact congrArg Subtype.val (hH' y hy), hK⟩
      left_inv := fun ⟨⟨H, K⟩, hHK, _, _⟩ ↦ Subtype.ext <| Prod.ext (by
        ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hHK hx⟩, hx, rfl⟩⟩) rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨H', _⟩⟩ ↦ Sigma.ext rfl <| heq_of_eq <| Subtype.ext <| by
        ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩ }
  have hsum_zero : ∑ x : Pair, w x.1.1 = 0 := by
    have : ∀ K : Ks, Fintype {H' : AddSubgroup K.1 // ∀ x ∈ H', p • x = 0} :=
      fun _ ↦ Fintype.ofFinite _
    rw [Fintype.sum_equiv ePairK (fun x : Pair ↦ w x.1.1)
        (fun y ↦ (-1 : ℝ) ^ (Nat.card y.2.1).factorization p *
          (p : ℝ) ^ (((Nat.card y.2.1).factorization p).choose 2))
        (fun ⟨⟨H, K⟩, hHK, _, _⟩ ↦ by dsimp [w, ePairK]; rw [hHcard hHK]), Fintype.sum_sigma]
    exact sum_eq_zero fun ⟨K, ⟨eK⟩⟩ _ ↦ sum_elemSubgroups_neg_one_pow
      (IsAddPGroup.of_card (hKcard K eK))
      (by rw [hKcard K eK]; exact one_lt_pow₀ hp.one_lt (by omega))
  have hmc (H : AddSubgroup G) (K' : AddSubgroup (G ⧸ H)) :
      (K'.comap (QuotientAddGroup.mk' H)).map (QuotientAddGroup.mk' H) = K' :=
    AddSubgroup.map_comap_eq_self
      (by rw [AddMonoidHom.range_eq_top.mpr (QuotientAddGroup.mk'_surjective H)]; exact le_top)
  let ePairH : Pair ≃ Σ H : Hs, {K' : AddSubgroup (G ⧸ H.1) //
      Nonempty (((G ⧸ H.1) ⧸ K') ≃+ pGroupOfDiagram p μ)} :=
    { toFun := fun ⟨⟨H, K⟩, hHK, hH, hK⟩ ↦
        have hfac_le : (Nat.card H).factorization p ≤ m := by
          have hdvd : Nat.card H ∣ p ^ m := ⟨Nat.card (K ⧸ H.addSubgroupOf K), by
            rw [mul_comm, hHcard hHK, ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup,
              hKcard K hK.some]⟩
          obtain ⟨a, ha, hHc⟩ := (Nat.dvd_prime_pow hp).mp hdvd
          rw [hHc, hp.factorization_pow, Finsupp.single_eq_same]; exact ha
        ⟨⟨H, hH, hfac_le⟩, ⟨K.map (QuotientAddGroup.mk' H),
          hK.map fun e ↦ (QuotientAddGroup.quotientQuotientEquivQuotient H K hHK).trans e⟩⟩
      invFun := fun ⟨⟨H, hH, _⟩, ⟨K', hK'⟩⟩ ↦ ⟨⟨H, K'.comap (QuotientAddGroup.mk' H)⟩,
        QuotientAddGroup.le_comap_mk' H K', hH,
        hK'.map fun e' ↦ (QuotientAddGroup.quotientQuotientEquivQuotient H _
          (QuotientAddGroup.le_comap_mk' H K')).symm.trans
          ((QuotientAddGroup.quotientAddEquivOfEq (hmc H K')).trans e')⟩
      left_inv := fun ⟨⟨H, K⟩, hHK, _, _⟩ ↦ Subtype.ext <| Prod.ext rfl <| by
        ext x; simp only [AddSubgroup.mem_comap, AddSubgroup.mem_map]
        refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩; rintro ⟨y, hy, hyx⟩
        have hxy : x - y + y ∈ K := K.add_mem (hHK ((QuotientAddGroup.eq_zero_iff _).mp
          (by change QuotientAddGroup.mk' H (x - y) = 0; rw [map_sub, hyx, sub_self]))) hy
        rwa [sub_add_cancel] at hxy
      right_inv := fun ⟨⟨H, _, _⟩, ⟨K', _⟩⟩ ↦ Sigma.ext rfl <| heq_of_eq <| Subtype.ext (hmc H K') }
  have : ∀ H : Hs, Fintype {K' : AddSubgroup (G ⧸ H.1) //
      Nonempty (((G ⧸ H.1) ⧸ K') ≃+ pGroupOfDiagram p μ)} := fun _ ↦ Fintype.ofFinite _
  refine Eq.trans ?_ hsum_zero
  rw [Fintype.sum_equiv ePairH (fun x : Pair ↦ w x.1.1) (fun y ↦ w y.1.1) (fun _ ↦ rfl),
    Fintype.sum_sigma]
  simp_rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm _ (w _)]
  rw [← sum_fiberwise_of_maps_to (g := fun H : Hs ↦ (Nat.card H.1).factorization p)
    (t := range (m + 1)) (fun H _ ↦ mem_range.mpr (Nat.lt_succ_of_le H.2.2))]
  refine sum_congr rfl fun r hr ↦ ?_; have hrρ : r ≤ ρ.card := by have := mem_range.mp hr; omega
  let s := univ.filter fun H : Hs ↦ (Nat.card H.1).factorization p = r
  let eS : s ≃ {H : AddSubgroup G // (∀ x ∈ H, p • x = 0) ∧ (Nat.card H).factorization p = r} :=
    ⟨fun ⟨⟨H, h1, _⟩, h2⟩ ↦ ⟨H, h1, (mem_filter.mp h2).2⟩, fun ⟨H, h1, h2⟩ ↦
      ⟨⟨H, h1, by have := mem_range.mp hr; omega⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have : ∀ lam : (ρ.card - r).Partition, Fintype {H : AddSubgroup G // (∀ x ∈ H, p • x = 0) ∧
      Nonempty ((G ⧸ H) ≃+ pGroupOfDiagram p (ofPartition lam))} := fun _ ↦ Fintype.ofFinite _
  rw [← sum_coe_sort s, Fintype.sum_equiv (eS.trans (elemSubgroupByQuotientEquiv p ρ hrρ))
    (fun x : s ↦ w x.1.1 * (Nat.card {K' : AddSubgroup (G ⧸ x.1.1) //
      Nonempty (((G ⧸ x.1.1) ⧸ K') ≃+ pGroupOfDiagram p μ)} : ℝ))
    (fun y ↦ (-1 : ℝ) ^ r * (p : ℝ) ^ r.choose 2 * (quotSubgroupCount p (ofPartition y.1) μ : ℝ))
    (fun ⟨⟨H, hH, hle⟩, hs⟩ ↦ by
      have hfac : (Nat.card H).factorization p = r := (mem_filter.mp hs).2
      have hQ := (elemSubgroupByQuotientEquiv p ρ hrρ (eS ⟨⟨H, hH, hle⟩, hs⟩)).2.2.2
      exact congrArg₂ (· * ·) (by dsimp only [w]; rw [hfac])
        (congrArg Nat.cast (card_quotSubgroup_congr hQ.some))), Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun lam _ ↦ ?_
  dsimp only; rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, ← elemQuotCount]
  ring
private noncomputable abbrev pSpec (p : ℕ) {d : ℕ} (f : stableSymmetricSubmodule ℝ d) : ℝ :=
  principalPsumSpec ℝ (p : ℝ) (DirectSum.of _ d f)
private noncomputable abbrev hlQSum (p k : ℕ) : stableSymmetricSubmodule ℝ k :=
  ∑ ν : k.Partition, pSpec p (stableHallLittlewoodQ ℝ ν (p : ℝ)⁻¹) •
    stableHallLittlewoodP ℝ ν (p : ℝ)⁻¹
private lemma hl_alt_pieri_sum_zero (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 0 < m) :
    ∑ r ∈ range (m + 1), (-(p : ℝ)⁻¹) ^ r •
      ((DirectSum.of _ r (stableEsymm ℝ r) : SymmetricFunction ℝ) *
        DirectSum.of _ (m - r) (hlQSum p (m - r))) = 0 := by
  classical
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hterm0 (r : ℕ) (hr : r ∈ range (m + 1)) :
      (-(p : ℝ)⁻¹) ^ r • ((DirectSum.of _ r (stableEsymm ℝ r) : SymmetricFunction ℝ) *
        DirectSum.of _ (m - r) (hlQSum p (m - r))) =
      DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℝ n)) m
        (∑ ν : (m - r).Partition, (-(p : ℝ)⁻¹) ^ r •
          (pSpec p (stableHallLittlewoodQ ℝ ν (p : ℝ)⁻¹) •
            ∑ μ : m.Partition with (ofPartition μ).IsVerticalStrip (ofPartition ν),
              hlPieriCoeff (ofPartition μ) (ofPartition ν) (p : ℝ)⁻¹ •
                stableHallLittlewoodP ℝ μ (p : ℝ)⁻¹)) := by
    have hof : (DirectSum.of _ (m - r) (hlQSum p (m - r)) : SymmetricFunction ℝ) =
        ∑ ν : (m - r).Partition, DirectSum.of _ (m - r)
          (pSpec p (stableHallLittlewoodQ ℝ ν (p : ℝ)⁻¹) •
            stableHallLittlewoodP ℝ ν (p : ℝ)⁻¹) := map_sum _ _ _
    rw [hof, mul_sum, smul_sum, map_sum]
    refine sum_congr rfl fun ν _ ↦ ?_
    rw [DirectSum.of_smul (R := ℝ) (M := fun n ↦ ↥(stableSymmetricSubmodule ℝ n)),
      mul_smul_comm, of_stableEsymm_mul_of_stableHallLittlewoodP_cast
      (Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hr)))]
    simp_rw [DirectSum.of_smul (R := ℝ) (M := fun n ↦ ↥(stableSymmetricSubmodule ℝ n))]
  rw [sum_congr rfl hterm0, ← map_sum,
    ← map_zero (DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℝ n)) m)]
  refine congrArg (DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℝ n)) m)
    ((stableHallLittlewoodPBasis ℝ m (p : ℝ)⁻¹).repr.injective (Finsupp.ext fun ρ ↦ ?_))
  simp only [map_zero, Finsupp.zero_apply, map_sum, Finsupp.finsetSum_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul, TauCeti.stableHallLittlewoodPBasis_repr_stableHallLittlewoodP,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  set D := ofPartition ρ; have hDcard : D.card = m := YoungDiagram.card_ofPartition ρ
  have hz : (p : ℝ) ^ (-(m : ℤ) - (D.rowWeight : ℤ)) * (∑ r ∈ range (m + 1),
      (-1 : ℝ) ^ r * (p : ℝ) ^ r.choose 2 * ∑ ν : (m - r).Partition,
        (elemQuotCount p D (ofPartition ν) : ℝ)) = 0 := by
    have hsum_m : ∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * (p : ℝ) ^ r.choose 2 *
        ∑ ν : (m - r).Partition, (elemQuotCount p D (ofPartition ν) : ℝ) = 0 := by
      have hltD : (⊥ : YoungDiagram).card < D.card := by
        rw [show (⊥ : YoungDiagram).card = 0 from rfl, hDcard]; exact hm
      have h0 := sum_elemQuotCount_mul_quotSubgroupCount_eq_zero p (ρ := D) (μ := ⊥) hltD
      simp only [quotSubgroupCount_bot, Nat.cast_one, mul_one,
        show (⊥ : YoungDiagram).card = 0 from rfl, Nat.sub_zero] at h0
      rw [← hDcard]; exact h0
    rw [hsum_m, mul_zero]
  rw [mul_sum] at hz; refine (sum_congr rfl fun r hr ↦ ?_).trans hz
  simp_rw [mul_sum]; refine sum_congr rfl fun ν _ ↦ ?_
  have hrle : r ≤ m := Nat.le_of_lt_succ (mem_range.mp hr); rw [← mul_sum, ← mul_sum,
    show (∑ τ : m.Partition with (ofPartition τ).IsVerticalStrip (ofPartition ν),
        if τ = ρ then hlPieriCoeff (ofPartition τ) (ofPartition ν) (p : ℝ)⁻¹ else 0) =
      if D.IsVerticalStrip (ofPartition ν) then hlPieriCoeff D (ofPartition ν) (p : ℝ)⁻¹ else 0 by
    simp only [sum_ite_eq', mem_filter, mem_univ, true_and]; rfl, pSpec,
    principalPsumSpec_stableHallLittlewoodQ, elemQuotCount_eq_hlPieriCoeff p D (ofPartition ν)]
  by_cases hvs : D.IsVerticalStrip (ofPartition ν)
  · rw [ite_eq_left hvs, ite_eq_left hvs, hDcard, YoungDiagram.card_ofPartition,
      Nat.sub_sub_self hrle, neg_pow, inv_pow, inv_pow, ← zpow_natCast (p : ℝ) r, ← zpow_neg,
      ← zpow_natCast (p : ℝ) (m - r + _), ← zpow_neg, ← zpow_natCast (p : ℝ) (r.choose 2)]
    have hpow : (p : ℝ) ^ (-(r : ℤ)) * (p : ℝ) ^ (-((m - r + (ofPartition ν).rowWeight : ℕ) : ℤ)) =
        (p : ℝ) ^ (-(m : ℤ) - (D.rowWeight : ℤ)) * ((p : ℝ) ^ (r.choose 2 : ℤ) *
          (p : ℝ) ^ ((D.rowWeight : ℤ) - ((ofPartition ν).rowWeight : ℤ) - (r.choose 2 : ℤ))) := by
      rw [← zpow_add₀ hp0, ← zpow_add₀ hp0, ← zpow_add₀ hp0]; congr 1; push_cast [hrle]; omega
    linear_combination (-1 : ℝ) ^ r * hlPieriCoeff D (ofPartition ν) (p : ℝ)⁻¹ * hpow
  · rw [ite_eq_right hvs, ite_eq_right hvs]; ring
private lemma pSpec_skewHallLittlewoodQ_eq_sum (p : ℕ) {d : ℕ}
    {D μ : YoungDiagram} (hle : μ.card ≤ D.card) (hd : d = D.card - μ.card)
    (lam : (μ.card + d).Partition) (hlam : ofPartition lam = D) :
    pSpec p (skewHallLittlewoodQ ℝ (p : ℝ)⁻¹ D μ) =
      ∑ ν : d.Partition, hlStructConst ℝ (p : ℝ)⁻¹ (shapePartition μ) ν lam *
        pSpec p (stableHallLittlewoodQ ℝ ν (p : ℝ)⁻¹) := by
  subst hd; obtain rfl : lam = (Nat.add_sub_of_le hle).symm ▸ shapePartition D :=
    YoungDiagram.ofPartition_injective <| by
      rw [hlam, ofPartition_cast, TauCeti.ofPartition_shapePartition]
  rw [pSpec, skewHallLittlewoodQ, dite_eq_left hle, map_sum, map_sum]
  exact sum_congr rfl fun ν _ ↦ by rw [DirectSum.of_smul, map_smul, smul_eq_mul]
private lemma skewHallLittlewoodQ_recurrence (p : ℕ) [Fact p.Prime] {ρ μ : YoungDiagram}
    [DecidableRel YoungDiagram.IsVerticalStrip] (h : μ.card < ρ.card) :
    ∑ r ∈ range (ρ.card - μ.card + 1), (-(p : ℝ)⁻¹) ^ r * ∑ lam : (ρ.card - r).Partition,
        (if ρ.IsVerticalStrip (ofPartition lam) then hlPieriCoeff ρ (ofPartition lam) (p : ℝ)⁻¹
          else 0) * pSpec p (skewHallLittlewoodQ ℝ (p : ℝ)⁻¹ (ofPartition lam) μ) = 0 := by
  set m := ρ.card - μ.card; have hm : 0 < m := by omega
  let Pμ : SymmetricFunction ℝ :=
    DirectSum.of _ μ.card (stableHallLittlewoodP ℝ (shapePartition μ) (p : ℝ)⁻¹)
  have hzero := congrArg (Pμ * ·) (hl_alt_pieri_sum_zero p hm); rw [mul_zero, mul_sum] at hzero
  have hterm (r : ℕ) (hr : r ∈ range (m + 1)) :
      Pμ * ((-(p : ℝ)⁻¹) ^ r • ((DirectSum.of _ r (stableEsymm ℝ r) : SymmetricFunction ℝ) *
        DirectSum.of _ (m - r) (hlQSum p (m - r)))) =
      DirectSum.of _ ρ.card ((-(p : ℝ)⁻¹) ^ r • ∑ lam : (ρ.card - r).Partition,
        pSpec p (skewHallLittlewoodQ ℝ (p : ℝ)⁻¹ (ofPartition lam) μ) •
        ∑ τ : ρ.card.Partition with (ofPartition τ).IsVerticalStrip (ofPartition lam),
          hlPieriCoeff (ofPartition τ) (ofPartition lam) (p : ℝ)⁻¹ •
            stableHallLittlewoodP ℝ τ (p : ℝ)⁻¹) := by
    have h1 : μ.card + (m - r) = ρ.card - r := by have := mem_range.mp hr; omega
    have h2 : (ρ.card - r) + r = ρ.card := by have := mem_range.mp hr; omega
    rw [mul_smul_comm, mul_left_comm]
    have hprod : Pμ * DirectSum.of _ (m - r) (hlQSum p (m - r)) =
        DirectSum.of _ (ρ.card - r) (∑ lam : (ρ.card - r).Partition,
          pSpec p (skewHallLittlewoodQ ℝ (p : ℝ)⁻¹ (ofPartition lam) μ) •
            stableHallLittlewoodP ℝ lam (p : ℝ)⁻¹) := by
      simp only [Pμ, hlQSum, map_sum, DirectSum.of_smul, mul_sum, mul_smul_comm,
        of_stableHallLittlewoodP_mul_cast (p : ℝ)⁻¹ h1]
      simp_rw [smul_sum, smul_smul]; rw [sum_comm]; refine sum_congr rfl fun lam _ ↦ ?_
      set D := ofPartition lam; have hD : D.card = ρ.card - r := YoungDiagram.card_ofPartition lam
      have hle : μ.card ≤ D.card := by omega
      rw [← sum_smul, pSpec_skewHallLittlewoodQ_eq_sum p hle (by omega)
        (h1.symm ▸ lam) (ofPartition_cast h1.symm lam)]
      exact congrArg (· • DirectSum.of (fun n ↦ ↥(stableSymmetricSubmodule ℝ n)) (ρ.card - r)
        (stableHallLittlewoodP ℝ lam (p : ℝ)⁻¹)) (sum_congr rfl fun _ _ ↦ mul_comm _ _)
    rw [hprod]; simp only [map_sum, DirectSum.of_smul, mul_sum, mul_smul_comm,
      of_stableEsymm_mul_of_stableHallLittlewoodP_cast h2]
  rw [sum_congr rfl hterm, ← map_sum] at hzero
  let reprρ := (stableHallLittlewoodPBasis ℝ ρ.card (p : ℝ)⁻¹).repr
  have hval : reprρ (∑ r ∈ range (m + 1), (-(p : ℝ)⁻¹) ^ r • ∑ lam : (ρ.card - r).Partition,
      pSpec p (skewHallLittlewoodQ ℝ (p : ℝ)⁻¹ (ofPartition lam) μ) •
      ∑ τ : ρ.card.Partition with (ofPartition τ).IsVerticalStrip (ofPartition lam),
        hlPieriCoeff (ofPartition τ) (ofPartition lam) (p : ℝ)⁻¹ •
          stableHallLittlewoodP ℝ τ (p : ℝ)⁻¹) (shapePartition ρ) = 0 := by
    rw [DirectSum.of_injective ρ.card (hzero.trans (map_zero _).symm), map_zero, Finsupp.zero_apply]
  have hrepr_term (r : ℕ) : reprρ ((-(p : ℝ)⁻¹) ^ r • ∑ lam : (ρ.card - r).Partition,
      pSpec p (skewHallLittlewoodQ ℝ (p : ℝ)⁻¹ (ofPartition lam) μ) •
      ∑ τ : ρ.card.Partition with (ofPartition τ).IsVerticalStrip (ofPartition lam),
        hlPieriCoeff (ofPartition τ) (ofPartition lam) (p : ℝ)⁻¹ •
          stableHallLittlewoodP ℝ τ (p : ℝ)⁻¹) (shapePartition ρ) =
    (-(p : ℝ)⁻¹) ^ r * ∑ lam : (ρ.card - r).Partition,
      (if ρ.IsVerticalStrip (ofPartition lam) then hlPieriCoeff ρ (ofPartition lam) (p : ℝ)⁻¹
        else 0) * pSpec p (skewHallLittlewoodQ ℝ (p : ℝ)⁻¹ (ofPartition lam) μ) := by
    simp only [reprρ, map_smul, Finsupp.smul_apply, smul_eq_mul, map_sum,
      Finsupp.finsetSum_apply, TauCeti.stableHallLittlewoodPBasis_repr_stableHallLittlewoodP,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_filter, mem_univ,
      true_and, TauCeti.ofPartition_shapePartition]
    exact congrArg _ (sum_congr rfl fun lam _ ↦ by split_ifs <;> ring)
  rw [map_sum, Finsupp.finsetSum_apply, sum_congr rfl fun r _ ↦ hrepr_term r] at hval; exact hval
private lemma quotSubgroupCount_recurrence (p : ℕ) [Fact p.Prime] {ρ μ : YoungDiagram}
    [DecidableRel YoungDiagram.IsVerticalStrip] (h : μ.card < ρ.card) :
    ∑ r ∈ range (ρ.card - μ.card + 1), (-(p : ℝ)⁻¹) ^ r * ∑ lam : (ρ.card - r).Partition,
        (if ρ.IsVerticalStrip (ofPartition lam) then hlPieriCoeff ρ (ofPartition lam) (p : ℝ)⁻¹
          else 0) * ((p : ℝ) ^ ((μ.rowWeight : ℤ) - ((ofPartition lam).rowWeight : ℤ) -
            (((ofPartition lam).card - μ.card : ℕ) : ℤ)) *
            (quotSubgroupCount p (ofPartition lam) μ : ℝ)) = 0 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  set m := ρ.card - μ.card
  have hscaled := congrArg ((p : ℝ) ^ ((μ.rowWeight : ℤ) - (ρ.rowWeight : ℤ) - (m : ℤ)) * ·)
    (sum_elemQuotCount_mul_quotSubgroupCount_eq_zero p h)
  rw [mul_zero, mul_sum] at hscaled; refine (sum_congr rfl fun r hr ↦ ?_).trans hscaled
  have hrm : r ≤ m := Nat.le_of_lt_succ (mem_range.mp hr)
  rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun lam _ ↦ ?_
  rw [elemQuotCount_eq_hlPieriCoeff p ρ (ofPartition lam)]
  by_cases hvs : ρ.IsVerticalStrip (ofPartition lam)
  · rw [ite_eq_left hvs, ite_eq_left hvs, YoungDiagram.card_ofPartition,
      Nat.sub_sub_self (by omega : r ≤ ρ.card), neg_pow, inv_pow, ← zpow_natCast (p : ℝ) r,
      ← zpow_neg, ← zpow_natCast (p : ℝ) (r.choose 2)]
    have hpow : (p : ℝ) ^ (-(r : ℤ)) * (p : ℝ) ^ ((μ.rowWeight : ℤ) -
          ((ofPartition lam).rowWeight : ℤ) - ((ρ.card - r - μ.card : ℕ) : ℤ)) =
        (p : ℝ) ^ ((μ.rowWeight : ℤ) - (ρ.rowWeight : ℤ) - (m : ℤ)) *
          ((p : ℝ) ^ (r.choose 2 : ℤ) * (p : ℝ) ^ ((ρ.rowWeight : ℤ) -
            ((ofPartition lam).rowWeight : ℤ) - (r.choose 2 : ℤ))) := by
      rw [← zpow_add₀ hp0, ← zpow_add₀ hp0, ← zpow_add₀ hp0]; congr 1; omega
    linear_combination (-1 : ℝ) ^ r * hlPieriCoeff ρ (ofPartition lam) (p : ℝ)⁻¹ *
      (quotSubgroupCount p (ofPartition lam) μ : ℝ) * hpow
  · rw [ite_eq_right hvs, ite_eq_right hvs]; ring
/-- **Principal specialization of skew dual Hall--Littlewood functions equals quotient subgroup
count**: for prime $p$ and $|\mu| \le |\lambda|$, $Q_{\lambda/\mu}(p^{-1}, p^{-2}, \dots; p^{-1}) =
p^{n(\mu) - n(\lambda) - (|\lambda| - |\mu|)} \#\{K \le G_\lambda : G_\lambda / K \simeq G_\mu\}$.
-/
theorem skewHallLittlewoodQ_principalPsumSpec (p : ℕ) [Fact p.Prime] {lam μ : YoungDiagram}
    (h : μ.card ≤ lam.card) : principalPsumSpec ℝ (p : ℝ)
        (DirectSum.of _ (lam.card - μ.card) (skewHallLittlewoodQ ℝ (p : ℝ)⁻¹ lam μ)) =
      (p : ℝ) ^ ((μ.rowWeight : ℤ) - (lam.rowWeight : ℤ) - ((lam.card - μ.card : ℕ) : ℤ)) *
        (quotSubgroupCount p lam μ : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  suffices hstrong : ∀ m : ℕ, ∀ (ρ μ : YoungDiagram), μ.card ≤ ρ.card → ρ.card - μ.card = m →
      pSpec p (skewHallLittlewoodQ ℝ (p : ℝ)⁻¹ ρ μ) =
        (p : ℝ) ^ ((μ.rowWeight : ℤ) - (ρ.rowWeight : ℤ) - ((ρ.card - μ.card : ℕ) : ℤ)) *
          (quotSubgroupCount p ρ μ : ℝ) from hstrong (lam.card - μ.card) lam μ h rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ρ μ hle hm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have hcard : ρ.card = μ.card := by omega
      have hgen : ∀ (d : ℕ) (_ : d = 0) (hadd : μ.card + d = ρ.card),
          ∑ ν : d.Partition, principalPsumSpec ℝ (p : ℝ) (DirectSum.of _ d
            (hlStructConst ℝ (p : ℝ)⁻¹ (shapePartition μ) ν (hadd.symm ▸ shapePartition ρ) •
              stableHallLittlewoodQ ℝ ν (p : ℝ)⁻¹)) = if ρ = μ then 1 else 0 := by
        rintro d rfl hadd; rw [Fintype.sum_unique, DirectSum.of_smul, map_smul, smul_eq_mul,
          stableHallLittlewoodQ_zero, SymmetricFunction.of_stableSymmetricOne, map_one,
          mul_one, hlStructConst_zero_right]
        exact if_congr ⟨fun h ↦ by
          have := congrArg ofPartition h
          rwa [TauCeti.ofPartition_shapePartition, ofPartition_cast,
            TauCeti.ofPartition_shapePartition, eq_comm] at this, fun h ↦ by subst h; rfl⟩ rfl rfl
      rw [pSpec, skewHallLittlewoodQ, dite_eq_left hle, map_sum, map_sum,
        hgen (ρ.card - μ.card) (by omega) (Nat.add_sub_of_le hle)]
      have : Finite (pGroupOfDiagram p ρ) := by infer_instance
      have : Finite (pGroupOfDiagram p μ) := by infer_instance
      have hKbot (K : AddSubgroup (pGroupOfDiagram p ρ))
          (e : (pGroupOfDiagram p ρ ⧸ K) ≃+ pGroupOfDiagram p μ) : K = ⊥ := by
        have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
        rw [Nat.card_congr e.toEquiv, natCard_pGroupOfDiagram, natCard_pGroupOfDiagram] at hlag
        have := (Nat.card_eq_one_iff_unique.mp (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos μ.card)
          (by rw [mul_one, ← (congrArg (p ^ ·) hcard.symm).trans hlag]))).1
        exact eq_bot_iff.mpr fun x hx ↦
          AddSubgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : K) 0))
      by_cases heq : ρ = μ
      · subst heq; have : Unique {K : AddSubgroup (pGroupOfDiagram p ρ) //
            Nonempty ((pGroupOfDiagram p ρ ⧸ K) ≃+ pGroupOfDiagram p ρ)} :=
          ⟨⟨⟨⊥, ⟨QuotientAddGroup.quotientBot⟩⟩⟩, fun ⟨K, ⟨e⟩⟩ ↦ Subtype.ext (hKbot K e)⟩
        simp [quotSubgroupCount]
      · have : IsEmpty {K : AddSubgroup (pGroupOfDiagram p ρ) //
            Nonempty ((pGroupOfDiagram p ρ ⧸ K) ≃+ pGroupOfDiagram p μ)} := ⟨fun ⟨K, ⟨e⟩⟩ ↦ by
          have hbot := hKbot K e; subst hbot
          exact heq ((nonempty_addEquiv_pGroupOfDiagram_iff p).mp
            ⟨QuotientAddGroup.quotientBot.symm.trans e⟩)⟩
        simp [heq, quotSubgroupCount]
    · have hlt : μ.card < ρ.card := by omega
      have hB := skewHallLittlewoodQ_recurrence p hlt
      have hC := quotSubgroupCount_recurrence p hlt; rw [hm, sum_range_succ'] at hB hC
      have hhead (f : YoungDiagram → ℝ) : (-(p : ℝ)⁻¹) ^ 0 * ∑ lam : (ρ.card - 0).Partition,
          (if ρ.IsVerticalStrip (ofPartition lam) then hlPieriCoeff ρ (ofPartition lam) (p : ℝ)⁻¹
            else 0) * f (ofPartition lam) = f ρ := by
        rw [pow_zero, one_mul]; refine (sum_eq_single (shapePartition ρ) (fun lam _ hne ↦ ?_)
          (fun h ↦ absurd (mem_univ _) h)).trans ?_
        · rw [ite_eq_right fun hvs ↦ hne <| YoungDiagram.ofPartition_injective <| by
            rw [TauCeti.ofPartition_shapePartition]
            exact YoungDiagram.ext (eq_of_subset_of_card_le hvs.le (by
              change ρ.card ≤ (ofPartition lam).card; rw [YoungDiagram.card_ofPartition])),
            zero_mul]
        · rw [TauCeti.ofPartition_shapePartition, ite_eq_left
            (YoungDiagram.isVerticalStrip_iff.mpr fun _ ↦ by omega),
            show hlPieriCoeff ρ ρ (p : ℝ)⁻¹ = 1 by simp [TauCeti.hlPieriCoeff_def], one_mul]
      rw [hhead (fun D ↦ pSpec p (skewHallLittlewoodQ ℝ (p : ℝ)⁻¹ D μ))] at hB
      rw [hhead (fun D ↦ (p : ℝ) ^ ((μ.rowWeight : ℤ) - (D.rowWeight : ℤ) -
        ((D.card - μ.card : ℕ) : ℤ)) * (quotSubgroupCount p D μ : ℝ))] at hC
      rw [sum_congr rfl fun k hk ↦ congrArg _ (sum_congr rfl fun lam _ ↦ by
        have := mem_range.mp hk; have := YoungDiagram.card_ofPartition lam
        rw [ih (m - (k + 1)) (by omega) (ofPartition lam) μ (by omega) (by omega)])] at hB
      linarith
/-- **Skew Hall--Littlewood $P$-function principal specialization equals centralizer-weighted
quotient count**: for prime $p$, Young diagrams $\lambda, \mu$, and $z \in \mathbb{R}$,
$P_{\lambda/\mu}(z p^{-1}, \dots; p^{-1}) = z^{|\lambda| - |\mu|} (a_\mu(p) / a_\lambda(p))
p^{n(\lambda) - n(\mu)} \#\{K \le G_\lambda : G_\lambda / K \simeq G_\mu\}$. -/
theorem skewHallLittlewoodPEval_eq_quotSubgroupCount (p : ℕ) [Fact p.Prime]
    (lam μ : YoungDiagram) (z : ℝ) : skewHallLittlewoodPEval p lam μ z = z ^ (lam.card - μ.card) *
        (hlCentralizerA μ (p : ℝ) / hlCentralizerA lam (p : ℝ)) *
        (p : ℝ) ^ ((lam.rowWeight : ℤ) - (μ.rowWeight : ℤ)) * (quotSubgroupCount p lam μ : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans hp1).ne'
  by_cases h : μ.card ≤ lam.card
  · rw [skewHallLittlewoodPEval, ite_eq_left h, skewHallLittlewoodP, DirectSum.of_smul, map_smul,
      smul_eq_mul, skewHallLittlewoodQ_principalPsumSpec p h,
      TauCeti.hlCentralizerA_def, TauCeti.hlCentralizerA_def]
    have hBlam : hlB lam (p : ℝ)⁻¹ ≠ 0 := (TauCeti.hlB_pos lam
      (inv_nonneg.mpr (lt_trans zero_lt_one hp1).le) (inv_lt_one_of_one_lt₀ hp1)).ne'
    have hpow : ((p : ℝ) ^ (μ.card + 2 * μ.rowWeight) / (p : ℝ) ^ (lam.card + 2 * lam.rowWeight)) *
        (p : ℝ) ^ ((lam.rowWeight : ℤ) - (μ.rowWeight : ℤ)) =
        (p : ℝ) ^ ((μ.rowWeight : ℤ) - (lam.rowWeight : ℤ) - ((lam.card - μ.card : ℕ) : ℤ)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hp0, ← zpow_add₀ hp0]; congr 1
      push_cast [h]; omega
    rw [← hpow]; field_simp [hBlam, pow_ne_zero _ hp0]
  · rw [skewHallLittlewoodPEval, ite_eq_right h,
      quotSubgroupCount_eq_zero_of_lt p (not_le.mp h), Nat.cast_zero, mul_zero]
end SkewHallLittlewood
end Papers.arxiv_2403_09909
