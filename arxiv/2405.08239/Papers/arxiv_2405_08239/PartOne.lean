module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Bjarne Schülke, "Hypergraphs
   Accumulate", arXiv:2405.08239, https://arxiv.org/abs/2405.08239, DOI:
   https://doi.org/10.1093/imrn/rnae289. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08239.Defs
public import PaperLib.Combinatorics.Hypergraph.Supersaturation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict Monotonicity of Ladder Turán Densities and Existence of $\alpha^{(k)}$ (Part I)

Formalization of Section 3.1 (Part I) of David Conlon and Bjarne Schülke, *Hypergraphs Accumulate*
(`arXiv:2405.08239`):

1. **Strict monotonicity (`strictMono_singleTuranDensity_ladder`)**: for every integer $k \ge 3$ and
   every $\ell \ge 1$, $\pi(L^{(k)}_\ell) < \pi(L^{(k)}_{\ell + 1})$. The base case $\ell = 1$
   follows from Erdős's characterization since $L^{(k)}_1$ is $k$-partite whereas $L^{(k)}_2$ is
   not; the inductive step $\ell \ge 2$ passes to the finite homomorphic-quotient family
   $\mathcal{L}^{(k)}_\ell$, extracts a linear-size apex blow-up $L^{(k)}_{\ell -
     1}(\varepsilon_1 n)$
   inside an extremal $\mathcal{L}^{(k)}_\ell$-free $k$-graph $H$, observes that no $(k - 1)$-subset
   of the blown-up apex set $T$ lies in any edge of $H$, and adds a complete balanced $k$-partite
   $k$-graph on $T$ to obtain an $L^{(k)}_{\ell + 1}$-free $k$-graph $H'$ with strictly higher edge
   density.
2. **Limit density $\alpha^{(k)} \in (0, 1)$ (`alpha`, `tendsto_singleTuranDensity_ladder_alpha`,
   `singleTuranDensity_ladder_lt_alpha`, `alpha_pos`, `alpha_lt_one`)**: defining
   $\alpha^{(k)} := \sup_{\ell \ge 1} \pi(L^{(k)}_\ell)$, strict monotonicity and the uniform upper
   bound $\pi(L^{(k)}_\ell) \le \pi(K^{(k)}_{2(k - 1) + 1}) < 1$ yield
   $\lim_{\ell \to \infty} \pi(L^{(k)}_\ell) = \alpha^{(k)} \in (0, 1)$ with
   $\pi(L^{(k)}_\ell) < \alpha^{(k)}$ for all $\ell \ge 1$.

## Main declarations

- `Papers.arxiv_2405_08239.strictMono_singleTuranDensity_ladder`
- `Papers.arxiv_2405_08239.alpha`
- `Papers.arxiv_2405_08239.tendsto_singleTuranDensity_ladder_alpha`
- `Papers.arxiv_2405_08239.singleTuranDensity_ladder_lt_alpha`
- `Papers.arxiv_2405_08239.alpha_pos`
- `Papers.arxiv_2405_08239.alpha_lt_one`

## Source correspondence

- `main.tex` (Section 3.1, lines 594–629): uniform upper bound
  $\pi(L^{(k)}_\ell) < 1$, inductive proof of $\pi(L^{(k)}_\ell) < \pi(L^{(k)}_{\ell + 1})$, and
  convergence $\lim_{\ell \to \infty} \pi(L^{(k)}_\ell) = \alpha^{(k)} \in (0, 1)$.

## Formalization Notes

None.
-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2405_08239

/-! ### 1. Inductive step: $\pi(L^{(k)}_\ell) < \pi(L^{(k)}_{\ell + 1})$ -/

section InductiveStep

/-- If $H$ is homomorphism-free of $L^{(k)}_{m + 2}$ and contains an embedded copy `φ` of the
extended ladder $L^{(k)}_{m + 1}(M)$, then no $(k - 1)$-subset of the apex clone set
$T = \{\varphi(\mathrm{inr}\, a) \mid a \in \mathrm{Fin}\, M\}$ is contained in any edge of $H$. -/
private lemma not_subset_edge_of_extLadder_embed {k m M n : ℕ} (hk : 3 ≤ k)
    {H : UniformHypergraph k (Fin n)}
    (hH_hom : (ladder (by omega : 1 ≤ k) (m + 2)).IsHomFree H)
    {φ : ExtLadderVertex k (m + 1) M → Fin n}
    (hφ : (extLadder (by omega : 1 ≤ k) (m + 1) M).IsEmbed H φ)
    {S : Finset (Fin n)}
    (hST : S ⊆ (univ : Finset (Fin M)).image fun a ↦ φ (Sum.inr a))
    (hScard : #S = k - 1) {e : Finset (Fin n)} (heH : e ∈ H.edges) (hSe : S ⊆ e) : False := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hfinj : Function.Injective φ := (isEmbed_iff.mp hφ).1
  have hfhom : (extLadder hk1 (m + 1) M).IsHom H φ := (isEmbed_iff.mp hφ).2
  -- Extract `t₀ ∈ e \ S` so `e = insert t₀ S`.
  have hecard : #e = k := H.edge_card e heH
  have hdiff_card : #(e \ S) = 1 := by
    rw [card_sdiff_of_subset hSe, hecard, hScard]; omega
  rcases card_eq_one.mp hdiff_card with ⟨t₀, ht₀⟩
  have he_eq : e = insert t₀ S := by
    rw [← sdiff_union_of_subset hSe, ht₀, singleton_union]
  -- Enumerate `S` as `{φ (Sum.inr (g j)) | j : Fin (k - 1)}`.
  have hS_pre_card : #((univ : Finset (Fin M)).filter fun a ↦ φ (Sum.inr a) ∈ S) = k - 1 := by
    refine (card_bij (fun a _ ↦ φ (Sum.inr a)) (fun a ha ↦ (mem_filter.mp ha).2)
      (fun a₁ _ a₂ _ hEq ↦ Sum.inr.inj (hfinj hEq)) (fun y hy ↦ ?_)).trans hScard
    rcases mem_image.mp (hST hy) with ⟨a, -, rfl⟩
    exact ⟨a, mem_filter.mpr ⟨mem_univ a, hy⟩, rfl⟩
  let eS := (Finset.equivFinOfCardEq hS_pre_card).symm
  let g : Fin (k - 1) → Fin M := fun j ↦ (eS j).1
  have hg_mem : ∀ j : Fin (k - 1), φ (Sum.inr (g j)) ∈ S :=
    fun j ↦ (mem_filter.mp (eS j).2).2
  have hg_inj : Function.Injective g := fun j₁ j₂ hEq ↦ eS.injective (Subtype.ext hEq)
  have hS_img : ((univ : Finset (Fin (k - 1))).image fun j ↦ φ (Sum.inr (g j))) = S := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun j _ ↦ hg_mem j) ?_
    rw [card_image_of_injective _ fun a b hEq ↦ hg_inj (Sum.inr.inj (hfinj hEq)),
      card_univ, Fintype.card_fin, hScard]
  -- Construct a homomorphism `ψ : L^{(k)}_{m + 2} → H` using `φ` on rungs `0..m`,
  -- `{φ (Sum.inr (g j))}` as rung `m + 1`, and `t₀` as the new apex.
  let ψ : LadderVertex k (m + 2) → Fin n :=
    Sum.elim
      (fun p ↦ if h : p.1.1 < m + 1
        then φ (Sum.inl (⟨p.1.1, h⟩, p.2))
        else φ (Sum.inr (g p.2)))
      (fun _ ↦ t₀)
  refine isHomFree_iff.mp hH_hom ψ (isHom_iff.mpr fun d hd ↦ ?_)
  let iso := extLadderIsoBlowupVertex hk1 (m + 1) M
  have hiso_symm_hom : ((ladder hk1 (m + 1)).blowupVertex (Sum.inr ()) M).IsHom
      (extLadder hk1 (m + 1) M) iso.symm :=
    (isEmbed_iff.mp iso.symm.isInducedEmbed.isEmbed).2
  rcases (mem_edges_ladder_iff hk1).mp hd with ⟨i, hlt, j, rfl⟩ | ⟨_, rfl⟩
  · -- Edge `insert (Sum.inl (i + 1, j)) (rung i)` with `i.1 + 1 < m + 2`.
    have hi_lt : i.1 < m + 1 := by omega
    have hrung_eq : (ladderRung k (m + 2) i).image ψ =
        (univ : Finset (Fin (k - 1))).image fun j' ↦ φ (Sum.inl (⟨i.1, hi_lt⟩, j')) := by
      rw [ladderRung_def, image_image]
      refine image_congr fun j' _ ↦ ?_
      dsimp [ψ]; split_ifs
      rfl
    rw [image_insert, hrung_eq]
    by_cases hsucc_lt : i.1 + 1 < m + 1
    · -- Internal edge of `L^{(k)}_{m + 1}` inside `extLadder`.
      have hψ_succ : ψ (Sum.inl (⟨i.1 + 1, hlt⟩, j)) =
          φ (Sum.inl (⟨i.1 + 1, hsucc_lt⟩, j)) := by
        dsimp [ψ]; split_ifs
        rfl
      rw [hψ_succ]
      let e₀ : Finset (LadderVertex k (m + 1)) :=
        insert (Sum.inl (⟨i.1 + 1, hsucc_lt⟩, j)) (ladderRung k (m + 1) ⟨i.1, hi_lt⟩)
      have he₀_mem : e₀ ∈ (ladder hk1 (m + 1)).edges :=
        (mem_edges_ladder_iff hk1).mpr
          (Or.inl ⟨⟨i.1, hi_lt⟩, show (⟨i.1, hi_lt⟩ : Fin (m + 1)).1 + 1 < m + 1 by dsimp; omega,
            j, rfl⟩)
      have he₀_not_apex : (Sum.inr () : LadderVertex k (m + 1)) ∉ e₀ := by
        intro hm
        simp only [e₀, Finset.mem_insert, reduceCtorEq, false_or] at hm
        rcases mem_ladderRung_iff.mp hm with ⟨j', hEq⟩
        exact Sum.inl_ne_inr hEq
      let d_blow : Finset ({u : LadderVertex k (m + 1) // u ≠ Sum.inr ()} ⊕ Fin M) :=
        e₀.attach.image fun u ↦ Sum.inl ⟨u.1, fun hEq ↦ he₀_not_apex (hEq ▸ u.2)⟩
      have hd_blow_proj :
          d_blow.image (blowupVertexProj (v := (Sum.inr () : LadderVertex k (m + 1)))) = e₀ := by
        rw [blowupVertexProj_def]
        ext u
        simp only [d_blow, mem_image, mem_attach, true_and, Subtype.exists]
        exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hEq⟩ ↦ (Sum.elim_inl _ _ _ ▸ hEq) ▸ hv,
          fun hu ↦ ⟨_, ⟨u, hu, rfl⟩, Sum.elim_inl _ _ _⟩⟩
      have hd_blow_card : #d_blow = k := by
        dsimp [d_blow]
        rw [card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (Sum.inl.inj h))),
          card_attach]
        exact (ladder hk1 (m + 1)).edge_card e₀ he₀_mem
      have hd_blow_mem : d_blow ∈ ((ladder hk1 (m + 1)).blowupVertex (Sum.inr ()) M).edges := by
        rw [mem_edges_blowupVertex_iff, hd_blow_proj]
        exact ⟨hd_blow_card, he₀_mem⟩
      have hd_eq : insert (φ (Sum.inl (⟨i.1 + 1, hsucc_lt⟩, j)))
          ((univ : Finset (Fin (k - 1))).image fun j' ↦ φ (Sum.inl (⟨i.1, hi_lt⟩, j'))) =
          (d_blow.image iso.symm).image φ := by
        ext x
        simp only [Finset.mem_insert, mem_image, mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨j', rfl⟩)
          · refine ⟨Sum.inl (⟨i.1 + 1, hsucc_lt⟩, j),
              ⟨Sum.inl ⟨Sum.inl (⟨i.1 + 1, hsucc_lt⟩, j), Sum.inl_ne_inr⟩,
                mem_image.mpr ⟨⟨Sum.inl (⟨i.1 + 1, hsucc_lt⟩, j),
                  Finset.mem_insert_self _ _⟩, mem_attach _ _, rfl⟩, ?_⟩, rfl⟩
            dsimp [iso]; rw [extLadderIsoBlowupVertex_symm_inl]
          · refine ⟨Sum.inl (⟨i.1, hi_lt⟩, j'),
              ⟨Sum.inl ⟨Sum.inl (⟨i.1, hi_lt⟩, j'), Sum.inl_ne_inr⟩,
                mem_image.mpr ⟨⟨Sum.inl (⟨i.1, hi_lt⟩, j'),
                  Finset.mem_insert_of_mem (mem_ladderRung_iff.mpr ⟨j', rfl⟩)⟩,
                  mem_attach _ _, rfl⟩, ?_⟩, rfl⟩
            dsimp [iso]; rw [extLadderIsoBlowupVertex_symm_inl]
        · rintro ⟨_, ⟨_, hd_mem, rfl⟩, rfl⟩
          rcases mem_image.mp hd_mem with ⟨⟨u, hu_mem⟩, -, rfl⟩
          rcases Finset.mem_insert.mp hu_mem with rfl | huR
          · dsimp [iso]; rw [extLadderIsoBlowupVertex_symm_inl]
            exact Or.inl rfl
          · rcases mem_ladderRung_iff.mp huR with ⟨j', rfl⟩
            dsimp [iso]; rw [extLadderIsoBlowupVertex_symm_inl]
            exact Or.inr ⟨j', rfl⟩
      rw [hd_eq]
      exact isHom_iff.mp hfhom _ (isHom_iff.mp hiso_symm_hom _ hd_blow_mem)
    · -- Top-rung edge of `L^{(k)}_{m + 1}` meeting clone `g j` of the apex.
      have hi_eq : i.1 = m := by omega
      have hψ_succ : ψ (Sum.inl (⟨i.1 + 1, hlt⟩, j)) = φ (Sum.inr (g j)) := by
        dsimp [ψ]; split_ifs
        rfl
      rw [hψ_succ]
      let e₀ : Finset (LadderVertex k (m + 1)) :=
        insert (Sum.inr ()) (ladderRung k (m + 1) ⟨i.1, hi_lt⟩)
      have he₀_mem : e₀ ∈ (ladder hk1 (m + 1)).edges := by
        dsimp [e₀]
        have hidx : (⟨i.1, hi_lt⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi_eq
        rw [hidx]
        exact (mem_edges_ladder_iff hk1).mpr (Or.inr ⟨by omega, rfl⟩)
      let d_blow : Finset ({u : LadderVertex k (m + 1) // u ≠ Sum.inr ()} ⊕ Fin M) :=
        insert (Sum.inr (g j))
          ((e₀.erase (Sum.inr ())).attach.image fun u ↦
            Sum.inl ⟨u.1, (mem_erase.mp u.2).1⟩)
      have hd_blow_proj :
          d_blow.image (blowupVertexProj (v := (Sum.inr () : LadderVertex k (m + 1)))) = e₀ := by
        rw [blowupVertexProj_def]
        ext u
        simp only [d_blow, mem_image, mem_attach, true_and, Subtype.exists, mem_erase, ne_eq,
          Finset.mem_insert]
        constructor
        · rintro ⟨_, rfl | ⟨v, ⟨_, hv⟩, rfl⟩, rfl⟩
          · exact mem_insert_self _ _
          · exact hv
        · intro hu
          by_cases hEq : u = Sum.inr ()
          · subst hEq; exact ⟨Sum.inr (g j), Or.inl rfl, rfl⟩
          · exact ⟨Sum.inl ⟨u, hEq⟩, Or.inr ⟨u, ⟨hEq, hu⟩, rfl⟩, rfl⟩
      have hd_blow_card : #d_blow = k := by
        dsimp [d_blow]
        rw [card_insert_of_notMem (by simp),
          card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (Sum.inl.inj h))),
          card_attach, card_erase_of_mem (mem_insert_self _ _),
          (ladder hk1 (m + 1)).edge_card e₀ he₀_mem]
        omega
      have hd_blow_mem : d_blow ∈ ((ladder hk1 (m + 1)).blowupVertex (Sum.inr ()) M).edges := by
        rw [mem_edges_blowupVertex_iff, hd_blow_proj]
        exact ⟨hd_blow_card, he₀_mem⟩
      have hd_eq : insert (φ (Sum.inr (g j)))
          ((univ : Finset (Fin (k - 1))).image fun j' ↦ φ (Sum.inl (⟨i.1, hi_lt⟩, j'))) =
          (d_blow.image iso.symm).image φ := by
        ext x
        simp only [Finset.mem_insert, mem_image, mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨j', rfl⟩)
          · refine ⟨Sum.inr (g j), ⟨Sum.inr (g j), Finset.mem_insert_self _ _, ?_⟩, rfl⟩
            dsimp [iso]; rw [extLadderIsoBlowupVertex_symm_inr]
          · refine ⟨Sum.inl (⟨i.1, hi_lt⟩, j'),
              ⟨Sum.inl ⟨Sum.inl (⟨i.1, hi_lt⟩, j'), Sum.inl_ne_inr⟩,
                Finset.mem_insert_of_mem (mem_image.mpr ⟨⟨Sum.inl (⟨i.1, hi_lt⟩, j'),
                  mem_erase.mpr ⟨Sum.inl_ne_inr, Finset.mem_insert_of_mem
                    (mem_ladderRung_iff.mpr ⟨j', rfl⟩)⟩⟩, mem_attach _ _, rfl⟩), ?_⟩, rfl⟩
            dsimp [iso]; rw [extLadderIsoBlowupVertex_symm_inl]
        · rintro ⟨_, ⟨_, hd_mem, rfl⟩, rfl⟩
          rcases Finset.mem_insert.mp hd_mem with rfl | hd_mem'
          · dsimp [iso]; rw [extLadderIsoBlowupVertex_symm_inr]
            exact Or.inl rfl
          · rcases mem_image.mp hd_mem' with ⟨⟨u, hu_erase⟩, -, rfl⟩
            rcases mem_erase.mp hu_erase with ⟨hne, hu_e₀⟩
            rcases Finset.mem_insert.mp hu_e₀ with rfl | huR
            · exact absurd rfl hne
            · rcases mem_ladderRung_iff.mp huR with ⟨j', rfl⟩
              dsimp [iso]; rw [extLadderIsoBlowupVertex_symm_inl]
              exact Or.inr ⟨j', rfl⟩
      rw [hd_eq]
      exact isHom_iff.mp hfhom _ (isHom_iff.mp hiso_symm_hom _ hd_blow_mem)
  · -- Top apex edge `insert (Sum.inr ()) (rung (m + 1))` maps to `insert t₀ S = e ∈ H.edges`.
    have hrung_top : (ladderRung k (m + 2) ⟨(m + 2) - 1, Nat.sub_lt (by omega)
      Nat.zero_lt_one⟩).image ψ = S := by
      rw [ladderRung_def, image_image, ← hS_img]
      refine image_congr fun j _ ↦ ?_
      dsimp [ψ]; split_ifs with h
      · omega
      · rfl
    rw [image_insert, hrung_top]
    change insert t₀ S ∈ H.edges
    rw [← he_eq]
    exact heH

/-- Adding a complete balanced $k$-partite $k$-graph on a subset $T$ (`#T = M`) to an
`L^{(k)}_{m + 2}`-free $k$-graph $H$ (no $(k - 1)$-subset of $T$ lying in an edge of $H$)
produces an `L^{(k)}_{m + 3}`-free $k$-graph $H'$ with `#H.edges + (M / k) ^ k` edges. -/
private lemma exists_add_balancedPartite_free_succ {k m M n : ℕ} (hk : 3 ≤ k)
    {H : UniformHypergraph k (Fin n)}
    (hH_free : ¬ (ladder (by omega : 1 ≤ k) (m + 2)).Embeds H)
    {T : Finset (Fin n)} (hTcard : #T = M)
    (hT_no_sub : ∀ {S : Finset (Fin n)}, S ⊆ T → #S = k - 1 → ∀ e ∈ H.edges, ¬ S ⊆ e) :
    ∃ H' : UniformHypergraph k (Fin n),
      ¬ (ladder (by omega : 1 ≤ k) (m + 3)).Embeds H' ∧
      #H.edges + (M / k) ^ k ≤ #H'.edges := by
  classical
  have hk1 : 1 ≤ k := by omega
  let s : ℕ := M / k
  have hks_le : k * s ≤ M := Nat.mul_div_le M k
  let eT : Fin M ≃ T := (Finset.equivFinOfCardEq hTcard).symm
  -- Partition `k * s` elements of `T` into `k` pairwise disjoint parts `T_c` of size `s`.
  let pt (c : Fin k) (j : Fin s) : Fin n :=
    (eT ⟨c.1 * s + j.1, by nlinarith [c.2, j.2]⟩).1
  have hpt_inj : Function.Injective (fun p : Fin k × Fin s ↦ pt p.1 p.2) := by
    intro ⟨c₁, j₁⟩ ⟨c₂, j₂⟩ hEq
    have hidx := congrArg Fin.val (eT.injective (Subtype.ext hEq))
    change c₁.1 * s + j₁.1 = c₂.1 * s + j₂.1 at hidx
    have hc : c₁ = c₂ := Fin.ext (by nlinarith [j₁.2, j₂.2])
    subst hc
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel hidx))
  have hpt_memT : ∀ c j, pt c j ∈ T := fun c j ↦ (eT _).2
  let part (c : Fin k) : Finset (Fin n) := (univ : Finset (Fin s)).image fun j ↦ pt c j
  have hpart_disj : ∀ {c₁ c₂ : Fin k}, c₁ ≠ c₂ → Disjoint (part c₁) (part c₂) := by
    intro c₁ c₂ hne
    refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases mem_image.mp hx₁ with ⟨j₁, -, rfl⟩
    rcases mem_image.mp hx₂ with ⟨j₂, -, hEq⟩
    exact hne (congrArg Prod.fst (hpt_inj (a₁ := (c₁, j₁)) (a₂ := (c₂, j₂)) hEq.symm))
  -- Complete balanced `k`-partite `k`-graph edges across `part 0, ..., part (k - 1)`.
  let edgeOfTuple (g : Fin k → Fin s) : Finset (Fin n) :=
    (univ : Finset (Fin k)).image fun c ↦ pt c (g c)
  have hedgeOfTuple_card : ∀ g, #(edgeOfTuple g) = k := fun g ↦ by
    dsimp [edgeOfTuple]
    rw [card_image_of_injective _ fun c₁ c₂ hEq ↦
      congrArg Prod.fst (hpt_inj (a₁ := (c₁, g c₁)) (a₂ := (c₂, g c₂)) hEq),
      card_univ, Fintype.card_fin]
  have hedgeOfTuple_inj : Function.Injective edgeOfTuple := by
    intro g₁ g₂ hEq
    funext c
    have hmem : pt c (g₁ c) ∈ edgeOfTuple g₂ := hEq ▸ mem_image_of_mem _ (mem_univ c)
    rcases mem_image.mp hmem with ⟨c', -, hc'⟩
    have hp := hpt_inj (a₁ := (c', g₂ c')) (a₂ := (c, g₁ c)) hc'
    have hc_eq : c' = c := (Prod.mk.inj hp).1
    subst hc_eq
    exact (Prod.mk.inj hp).2.symm
  let E_new : Finset (Finset (Fin n)) := (univ : Finset (Fin k → Fin s)).image edgeOfTuple
  have hE_new_card : #E_new = s ^ k := by
    dsimp [E_new]
    rw [card_image_of_injective _ hedgeOfTuple_inj, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hE_new_subT : ∀ e ∈ E_new, e ⊆ T := by
    intro e he
    rcases mem_image.mp he with ⟨g, -, rfl⟩
    exact image_subset_iff.mpr fun c _ ↦ hpt_memT c (g c)
  -- `H.edges` and `E_new` are disjoint since any `e ∈ E_new` has a `(k - 1)`-subset in `T`.
  have hdisj_edges : Disjoint H.edges E_new := by
    refine disjoint_left.mpr fun e heH heNew ↦ ?_
    have he_card : #e = k := H.edge_card e heH
    have he_ne : e.Nonempty := card_pos.mp (by omega)
    rcases he_ne with ⟨x₀, hx₀⟩
    have hsub_T : e.erase x₀ ⊆ T := (erase_subset _ _).trans (hE_new_subT e heNew)
    have hsub_card : #(e.erase x₀) = k - 1 := by rw [card_erase_of_mem hx₀, he_card]
    exact hT_no_sub hsub_T hsub_card e heH (erase_subset _ _)
  let H' : UniformHypergraph k (Fin n) := {
    edges := H.edges ∪ E_new
    edge_card := fun e he ↦ by
      rcases mem_union.mp he with heH | heNew
      · exact H.edge_card e heH
      · rcases mem_image.mp heNew with ⟨g, -, rfl⟩
        exact hedgeOfTuple_card g
  }
  refine ⟨H', ?_, ?_⟩
  · -- Show `H'` is `L^{(k)}_{m + 3}`-free.
    intro hemb
    rcases embeds_iff.mp hemb with ⟨u, hu⟩
    have hu_inj : Function.Injective u := (isEmbed_iff.mp hu).1
    have hu_hom : (ladder hk1 (m + 3)).IsHom H' u := (isEmbed_iff.mp hu).2
    let R (i : Fin (m + 3)) : Finset (Fin n) := (ladderRung k (m + 3) i).image u
    have hR_card : ∀ i, #(R i) = k - 1 := fun i ↦ by
      dsimp [R]
      rw [card_image_of_injective _ hu_inj, card_ladderRung]
    -- Since `L^{(k)}_{m + 2}` embeds into `L^{(k)}_{m + 3}` via rungs `0..(m + 1)` and apex
    -- `Sum.inl (m + 2, 0)`, not all edges of `L^{(k)}_{m + 3}` with `i.1 + 1 < m + 3` map into
    -- `H.edges` (otherwise `L^{(k)}_{m + 2}` would embed into `H`).
    have h_not_all_H : ¬ ∀ (i : Fin (m + 3)) (hlt : i.1 + 1 < m + 3) (j : Fin (k - 1)),
        insert (u (Sum.inl (⟨i.1 + 1, hlt⟩, j))) (R i) ∈ H.edges := by
      intro hall
      apply hH_free
      let j₀ : Fin (k - 1) := ⟨0, by omega⟩
      let f : LadderVertex k (m + 2) → Fin n :=
        u ∘ Sum.elim (fun p ↦ Sum.inl (p.1.castSucc, p.2))
              (fun _ ↦ Sum.inl (⟨m + 2, Nat.lt_succ_self _⟩, j₀))
      have hfinj : Function.Injective f := by
        refine hu_inj.comp ?_
        rintro (⟨i₁, j₁⟩ | ⟨⟩) (⟨i₂, j₂⟩ | ⟨⟩) hEq
        · have hp := Prod.mk.inj (Sum.inl.inj hEq)
          exact congrArg Sum.inl (Prod.ext (Fin.castSucc_injective _ hp.1) hp.2)
        · have hval := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj hEq)).1
          dsimp at hval; omega
        · have hval := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj hEq)).1
          dsimp at hval; omega
        · rfl
      refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
      rcases (mem_edges_ladder_iff hk1).mp he with ⟨i, hlt, j, rfl⟩ | ⟨_, rfl⟩
      · have hrung_eq : (ladderRung k (m + 2) i).image f = R i.castSucc := by
          dsimp [R]; rw [ladderRung_def, ladderRung_def, image_image, image_image]; rfl
        rw [image_insert, hrung_eq]
        exact hall i.castSucc (by dsimp; omega) j
      · have hrung_eq : (ladderRung k (m + 2) ⟨(m + 2) - 1, Nat.sub_lt (by omega)
        Nat.zero_lt_one⟩).image f =
            R ⟨m + 1, by omega⟩ := by
          dsimp [R]; rw [ladderRung_def, ladderRung_def, image_image, image_image]
          refine image_congr fun j _ ↦ ?_
          dsimp [f]
        rw [image_insert, hrung_eq]
        exact hall ⟨m + 1, by omega⟩ (by dsimp; omega) j₀
    push Not at h_not_all_H
    rcases h_not_all_H with ⟨i, hlt, j₀, hnotH⟩
    -- The edge `insert (u (Sum.inl (i + 1, j₀))) (R i)` lies in `H'.edges \ H.edges`, hence in
    -- `E_new`.
    have hedge_H' : insert (u (Sum.inl (⟨i.1 + 1, hlt⟩, j₀))) (R i) ∈ H'.edges := by
      have hsrc : insert (Sum.inl (⟨i.1 + 1, hlt⟩, j₀)) (ladderRung k (m + 3) i) ∈
          (ladder hk1 (m + 3)).edges :=
        (mem_edges_ladder_iff hk1).mpr (Or.inl ⟨i, hlt, j₀, rfl⟩)
      simpa [R] using isHom_iff.mp hu_hom _ hsrc
    have hedge_Enew : insert (u (Sum.inl (⟨i.1 + 1, hlt⟩, j₀))) (R i) ∈ E_new := by
      rcases mem_union.mp hedge_H' with h1 | h2
      · exact absurd h1 hnotH
      · exact h2
    -- In particular, `R i ⊆ T`.
    have hRi_subT : R i ⊆ T :=
      (subset_insert _ _).trans (hE_new_subT _ hedge_Enew)
    -- Therefore, for EVERY `j : Fin (k - 1)`, `insert (u (Sum.inl (i + 1, j))) (R i)` cannot lie in
    -- `H.edges` (since `R i ⊆ T` has size `k - 1`), so it must lie in `E_new`.
    have h_all_Enew : ∀ j : Fin (k - 1),
        insert (u (Sum.inl (⟨i.1 + 1, hlt⟩, j))) (R i) ∈ E_new := by
      intro j
      have hmemH' : insert (u (Sum.inl (⟨i.1 + 1, hlt⟩, j))) (R i) ∈ H'.edges := by
        have hsrc : insert (Sum.inl (⟨i.1 + 1, hlt⟩, j)) (ladderRung k (m + 3) i) ∈
            (ladder hk1 (m + 3)).edges :=
          (mem_edges_ladder_iff hk1).mpr (Or.inl ⟨i, hlt, j, rfl⟩)
        simpa [R] using isHom_iff.mp hu_hom _ hsrc
      rcases mem_union.mp hmemH' with h1 | h2
      · exact absurd (subset_insert _ _) (hT_no_sub hRi_subT (hR_card i) _ h1)
      · exact h2
    -- Since `hedge_Enew` hits each `part c` once, `u (Sum.inl (i + 1, j₀))` belongs to `part c₀`
    -- for some `c₀ : Fin k`, and `R i` contains no element of `part c₀`.
    rcases mem_image.mp hedge_Enew with ⟨g₀, -, hg₀⟩
    have hx₀_mem : u (Sum.inl (⟨i.1 + 1, hlt⟩, j₀)) ∈ edgeOfTuple g₀ :=
      hg₀ ▸ mem_insert_self _ _
    rcases mem_image.mp hx₀_mem with ⟨c₀, -, hc₀⟩
    have hRi_disj_c₀ : Disjoint (R i) (part c₀) := by
      refine disjoint_left.mpr fun y hyR hyc₀ ↦ ?_
      rcases mem_image.mp hyc₀ with ⟨s', -, rfl⟩
      have hy_mem : pt c₀ s' ∈ edgeOfTuple g₀ := hg₀ ▸ mem_insert_of_mem hyR
      rcases mem_image.mp hy_mem with ⟨c', -, hc'⟩
      have hp' := hpt_inj (a₁ := (c', g₀ c')) (a₂ := (c₀, s')) hc'
      have hc_eq : c' = c₀ := (Prod.mk.inj hp').1
      subst hc_eq
      have hs_eq : g₀ c' = s' := (Prod.mk.inj hp').2
      have hsame : u (Sum.inl (⟨i.1 + 1, hlt⟩, j₀)) = pt c' s' := hc₀.symm.trans (by rw [hs_eq])
      have hne_rung : Sum.inl (⟨i.1 + 1, hlt⟩, j₀) ∉ ladderRung k (m + 3) i := by
        intro hm
        rcases mem_ladderRung_iff.mp hm with ⟨j', hEq⟩
        have := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj hEq)).1
        dsimp at this; omega
      rcases mem_image.mp hyR with ⟨v, hvR, hvu⟩
      exact hne_rung (hu_inj (hsame.trans hvu.symm) ▸ hvR)
    -- Consequently, for every `j : Fin (k - 1)`, `u (Sum.inl (i + 1, j))` also lies in `part c₀`!
    have h_next_in_c₀ : ∀ j : Fin (k - 1), u (Sum.inl (⟨i.1 + 1, hlt⟩, j)) ∈ part c₀ := by
      intro j
      rcases mem_image.mp (h_all_Enew j) with ⟨gj, -, hgj⟩
      have hmem_c₀ : pt c₀ (gj c₀) ∈ insert (u (Sum.inl (⟨i.1 + 1, hlt⟩, j))) (R i) :=
        hgj ▸ mem_image_of_mem _ (mem_univ c₀)
      rcases Finset.mem_insert.mp hmem_c₀ with hEq | hyR
      · exact hEq ▸ mem_image_of_mem _ (mem_univ (gj c₀))
      · exact absurd (mem_image_of_mem _ (mem_univ (gj c₀)))
          (disjoint_left.mp hRi_disj_c₀ hyR)
    -- Now consider any edge of `L^{(k)}_{m + 3}` containing `R (i + 1)`!
    let i_next : Fin (m + 3) := ⟨i.1 + 1, hlt⟩
    have hRi_next_subT : R i_next ⊆ T := by
      dsimp [R]; rw [ladderRung_def, image_image, image_subset_iff]
      intro j _
      exact (hE_new_subT _ (h_all_Enew j)) (mem_insert_self _ _)
    obtain ⟨e_top, he_top_H', hRi_next_sub⟩ :
        ∃ e_top ∈ H'.edges, R i_next ⊆ e_top := by
      by_cases hlt2 : i_next.1 + 1 < m + 3
      · let j₁ : Fin (k - 1) := ⟨0, by omega⟩
        refine ⟨insert (u (Sum.inl (⟨i_next.1 + 1, hlt2⟩, j₁))) (R i_next), ?_, subset_insert _ _⟩
        have hsrc : insert (Sum.inl (⟨i_next.1 + 1, hlt2⟩, j₁)) (ladderRung k (m + 3) i_next) ∈
            (ladder hk1 (m + 3)).edges :=
          (mem_edges_ladder_iff hk1).mpr (Or.inl ⟨i_next, hlt2, j₁, rfl⟩)
        simpa [R] using isHom_iff.mp hu_hom _ hsrc
      · have hi_last : i_next = ⟨(m + 3) - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := by
          apply Fin.ext; dsimp [i_next] at hlt2 ⊢; omega
        refine ⟨insert (u (Sum.inr ())) (R i_next), ?_, subset_insert _ _⟩
        have hsrc : insert (Sum.inr ()) (ladderRung k (m + 3) i_next) ∈
            (ladder hk1 (m + 3)).edges := by
          rw [hi_last]; exact (mem_edges_ladder_iff hk1).mpr (Or.inr ⟨by omega, rfl⟩)
        simpa [R] using isHom_iff.mp hu_hom _ hsrc
    rcases mem_union.mp he_top_H' with h1 | h2
    · -- Cannot lie in `H.edges` because `R i_next ⊆ T` has size `k - 1`.
      exact hT_no_sub hRi_next_subT (hR_card i_next) e_top h1 hRi_next_sub
    · -- Cannot lie in `E_new` because `R i_next` has two distinct vertices in `part c₀` (`k ≥ 3`).
      rcases mem_image.mp h2 with ⟨g_top, -, rfl⟩
      let v₀ : Fin n := u (Sum.inl (i_next, ⟨0, by omega⟩))
      let v₁ : Fin n := u (Sum.inl (i_next, ⟨1, by omega⟩))
      have hv₀_mem : v₀ ∈ edgeOfTuple g_top :=
        hRi_next_sub (mem_image_of_mem _ (mem_ladderRung_iff.mpr ⟨⟨0, by omega⟩, rfl⟩))
      have hv₁_mem : v₁ ∈ edgeOfTuple g_top :=
        hRi_next_sub (mem_image_of_mem _ (mem_ladderRung_iff.mpr ⟨⟨1, by omega⟩, rfl⟩))
      rcases mem_image.mp (h_next_in_c₀ ⟨0, by omega⟩) with ⟨s₀, -, hs₀⟩
      rcases mem_image.mp (h_next_in_c₀ ⟨1, by omega⟩) with ⟨s₁, -, hs₁⟩
      rcases mem_image.mp hv₀_mem with ⟨c₁, -, hc₁⟩
      rcases mem_image.mp hv₁_mem with ⟨c₂, -, hc₂⟩
      have hc₁_eq : c₁ = c₀ := (Prod.mk.inj (hpt_inj (hc₁.trans hs₀.symm))).1
      have hc₂_eq : c₂ = c₀ := (Prod.mk.inj (hpt_inj (hc₂.trans hs₁.symm))).1
      subst hc₁_eq; subst hc₂_eq
      have hv01_eq : v₀ = v₁ := hc₁.symm.trans hc₂
      have h01 := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj (hu_inj hv01_eq))).2
      dsimp at h01; norm_num at h01
  · -- Edge count of `H'` is `#H.edges + s ^ k`.
    rw [Finset.card_union_of_disjoint hdisj_edges, hE_new_card]

/-- Inductive step for Section 3.1: for `3 ≤ k` and `m : ℕ`, if
$\pi(L^{(k)}_{m + 1}) < \pi(L^{(k)}_{m + 2})$, then
$\pi(L^{(k)}_{m + 2}) < \pi(L^{(k)}_{m + 3})$. -/
private lemma singleTuranDensity_ladder_succ_of_prev {k m : ℕ} (hk : 3 ≤ k)
    (hprev : singleTuranDensity (ladder (by omega : 1 ≤ k) (m + 1)) <
      singleTuranDensity (ladder (by omega : 1 ≤ k) (m + 2))) :
    singleTuranDensity (ladder (by omega : 1 ≤ k) (m + 2)) <
      singleTuranDensity (ladder (by omega : 1 ≤ k) (m + 3)) := by
  have hk1 : 1 ≤ k := by omega
  let L_prev := ladder hk1 (m + 1)
  let L_curr := ladder hk1 (m + 2)
  let L_next := ladder hk1 (m + 3)
  let η : ℝ := singleTuranDensity L_curr - singleTuranDensity L_prev
  have hη : 0 < η := sub_pos.mpr hprev
  rcases exists_embeds_blowupVertex_ceil.{0} L_prev (half_pos hη) with ⟨ε₁, hε₁, N₁, hsup⟩
  let ε₂ : ℝ := min (η / 4) ((ε₁ / ((k : ℝ) + 1)) ^ k / 4)
  have hε₂_pos : 0 < ε₂ := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    positivity
  have hε₂_le_η : ε₂ ≤ η / 4 := min_le_left _ _
  have hε₂_le_pow : ε₂ ≤ (ε₁ / ((k : ℝ) + 1)) ^ k / 4 := min_le_right _ _
  have hhom_eq : homTuranDensity L_curr = singleTuranDensity L_curr :=
    homTuranDensity_eq_singleTuranDensity L_curr
  have htend_hom := Metric.tendsto_atTop.mp
    (tendsto_homTuranNumber_div_choose_homTuranDensity L_curr) ε₂ hε₂_pos
  have htend_next := Metric.tendsto_atTop.mp
    (tendsto_singleTuranNumber_div_choose L_next) ε₂ hε₂_pos
  rcases htend_hom with ⟨N₂, hN₂⟩
  rcases htend_next with ⟨N₃, hN₃⟩
  let N₄ : ℕ := Nat.ceil ((k : ℝ) * ((k : ℝ) + 1) / ε₁)
  let n : ℕ := max (max N₁ N₂) (max N₃ (max N₄ (max k 1)))
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnN₂ : N₂ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnN₃ : N₃ ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnN₄ : N₄ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hkn : k ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hchoose_le_pow : (n.choose k : ℝ) ≤ (n : ℝ) ^ k :=
    by exact_mod_cast Nat.choose_le_pow n k
  -- Pick an extremal `homQuotientFamily L_curr`-free `k`-graph `H` on `Fin n`.
  have hemp_free : IsFree (homQuotientFamily L_curr) (empty k (Fin n)) := by
    rw [isFree_homQuotientFamily_iff_isHomFree, isHomFree_iff]
    intro ψ hψ
    have he_top : insert (Sum.inr () : LadderVertex k (m + 2))
        (ladderRung k (m + 2) ⟨(m + 2) - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩) ∈
        L_curr.edges :=
      (mem_edges_ladder_iff hk1).mpr (Or.inr ⟨by omega, rfl⟩)
    have hmem := isHom_iff.mp hψ _ he_top
    simp [edges_empty] at hmem
  rcases exists_isFree_card_edges_eq_turanNumber hemp_free with ⟨H, hH_free_fam, hH_card⟩
  have hH_hom_free : L_curr.IsHomFree H :=
    (isFree_homQuotientFamily_iff_isHomFree).mp hH_free_fam
  have hH_not_embeds : ¬ L_curr.Embeds H := hH_hom_free.not_embeds
  -- Lower bound `#H.edges` via `homTuranDensity L_curr = singleTuranDensity L_curr`.
  have hdist_hom := hN₂ n hnN₂
  rw [Real.dist_eq, abs_sub_lt_iff] at hdist_hom
  have hH_edges_lo : (singleTuranDensity L_curr - ε₂) * (n.choose k : ℝ) ≤ (#H.edges : ℝ) := by
    rw [hH_card, ← homTuranNumber_def, ← hhom_eq]
    have h1 : homTuranDensity L_curr - ε₂ < (homTuranNumber L_curr n : ℝ) / (n.choose k : ℝ) := by
      linarith [hdist_hom.2]
    exact ((lt_div_iff₀ hchoose_pos).mp h1).le
  have hH_edges_sup : (singleTuranDensity L_prev + η / 2) * (n.choose k : ℝ) ≤ (#H.edges : ℝ) := by
    have hcoef : singleTuranDensity L_prev + η / 2 ≤ singleTuranDensity L_curr - ε₂ := by
      dsimp [η]; linarith
    exact (mul_le_mul_of_nonneg_right hcoef hchoose_pos.le).trans hH_edges_lo
  -- Extract `extLadder hk1 (m + 1) M` in `H` where `M = ⌈ε₁ * n⌉₊`.
  let M : ℕ := ⌈ε₁ * (n : ℝ)⌉₊
  have hemb_blow : (L_prev.blowupVertex (Sum.inr ()) M).Embeds H := by
    have h := hsup (Sum.inr ()) H (by simpa using hnN₁) (by simpa using hH_edges_sup)
    rw [Fintype.card_fin] at h
    exact h
  rcases embeds_iff.mp ((extLadder_embeds_iff hk1).mpr hemb_blow) with ⟨φ, hφ⟩
  let T : Finset (Fin n) := (univ : Finset (Fin M)).image fun a ↦ φ (Sum.inr a)
  have hTcard : #T = M := by
    dsimp [T]
    rw [card_image_of_injective _ fun a₁ a₂ hEq ↦ Sum.inr.inj ((isEmbed_iff.mp hφ).1 hEq),
      card_univ, Fintype.card_fin]
  -- Build `H'` on `Fin n` that is `L_next`-free with `#H.edges + (M / k) ^ k ≤ #H'.edges`.
  rcases exists_add_balancedPartite_free_succ hk hH_not_embeds hTcard
    (fun hST hScard e heH hSe ↦ not_subset_edge_of_extLadder_embed hk hH_hom_free hφ hST hScard
      heH hSe)
    with ⟨H', hH'_free, hH'_edges⟩
  have hH'_le_num : #H'.edges ≤ singleTuranNumber L_next n :=
    card_edges_le_singleTuranNumber hH'_free
  -- Quantitative comparison: `((M / k) : ℝ) ^ k > 2 * ε₂ * n.choose k`.
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε₁n_ge : (k : ℝ) * ((k : ℝ) + 1) ≤ ε₁ * (n : ℝ) := by
    have h1 : ((k : ℝ) * ((k : ℝ) + 1)) / ε₁ ≤ (n : ℝ) :=
      (Nat.ceil_le.mp hnN₄).trans (Nat.cast_le.mpr (le_refl n))
    linarith [(div_le_iff₀ hε₁).mp h1]
  have hM_ge : ε₁ * (n : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
  have hs_real_ge : (ε₁ / ((k : ℝ) + 1)) * (n : ℝ) ≤ ((M / k : ℕ) : ℝ) := by
    have hdiv_ge : (M : ℝ) / (k : ℝ) - 1 < ((M / k : ℕ) : ℝ) := by
      have hrem : (M : ℝ) = (k : ℝ) * ((M / k : ℕ) : ℝ) + ((M % k : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod M k).symm
      have hmod_lt : ((M % k : ℕ) : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt M (by omega))
      rw [div_sub_one hk_real_pos.ne', div_lt_iff₀ hk_real_pos]
      linarith
    have hstep : (ε₁ / ((k : ℝ) + 1)) * (n : ℝ) ≤ (M : ℝ) / (k : ℝ) - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hk_real_pos]
      have hmul : (ε₁ / ((k : ℝ) + 1)) * (n : ℝ) * (k : ℝ) + (k : ℝ) ≤ ε₁ * (n : ℝ) := by
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [← sub_nonneg]
        have hid : ε₁ * (n : ℝ) - ((ε₁ / ((k : ℝ) + 1)) * (n : ℝ) * (k : ℝ) + (k : ℝ)) =
            (ε₁ * (n : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) / ((k : ℝ) + 1) := by
          field_simp [hpos.ne']; ring
        rw [hid]
        exact div_nonneg (sub_nonneg.mpr hε₁n_ge) hpos.le
      linarith
    linarith
  have hpow_gt : 2 * ε₂ * (n.choose k : ℝ) < (((M / k : ℕ) : ℝ) ^ k) := by
    have hbase_nonneg : 0 ≤ (ε₁ / ((k : ℝ) + 1)) * (n : ℝ) := by positivity
    have hpow1 : ((ε₁ / ((k : ℝ) + 1)) * (n : ℝ)) ^ k ≤ ((M / k : ℕ) : ℝ) ^ k :=
      pow_le_pow_left₀ hbase_nonneg hs_real_ge k
    have hpow2 : 2 * ε₂ * (n.choose k : ℝ) < ((ε₁ / ((k : ℝ) + 1)) * (n : ℝ)) ^ k := by
      rw [mul_pow]
      have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
      calc 2 * ε₂ * (n.choose k : ℝ)
          ≤ 2 * ε₂ * (n : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hchoose_le_pow (by positivity)
        _ ≤ 2 * ((ε₁ / ((k : ℝ) + 1)) ^ k / 4) * (n : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hε₂_le_pow (by norm_num)) hn_pow_pos.le
        _ < (ε₁ / ((k : ℝ) + 1)) ^ k * (n : ℝ) ^ k := by
            have hbase_pos : (0 : ℝ) < (ε₁ / ((k : ℝ) + 1)) ^ k := by positivity
            nlinarith
    exact lt_of_lt_of_le hpow2 hpow1
  have hdist_next := hN₃ n hnN₃
  rw [Real.dist_eq, abs_sub_lt_iff] at hdist_next
  have hnum_next_ub : (singleTuranNumber L_next n : ℝ) <
      (singleTuranDensity L_next + ε₂) * (n.choose k : ℝ) := by
    have h1 : (singleTuranNumber L_next n : ℝ) / (n.choose k : ℝ) <
        singleTuranDensity L_next + ε₂ := by linarith [hdist_next.1]
    exact (div_lt_iff₀ hchoose_pos).mp h1
  have hH'_real : (#H.edges : ℝ) + ((M / k : ℕ) : ℝ) ^ k ≤ (#H'.edges : ℝ) := by
    exact_mod_cast hH'_edges
  have hnum_real : (#H'.edges : ℝ) ≤ (singleTuranNumber L_next n : ℝ) :=
    Nat.cast_le.mpr hH'_le_num
  have hchain : (singleTuranDensity L_curr + ε₂) * (n.choose k : ℝ) <
      (singleTuranDensity L_next + ε₂) * (n.choose k : ℝ) := by
    linarith [hH_edges_lo, hpow_gt, hH'_real, hnum_real, hnum_next_ub]
  linarith [lt_of_mul_lt_mul_right hchain hchoose_pos.le]

end InductiveStep

/-! ### 2. Strict monotonicity and existence of $\alpha^{(k)} \in (0, 1)$ -/

section AlphaLimit

/-- **Part I (strict monotonicity)**: for every integer $k \ge 3$, the Turán density sequence
$\ell \mapsto \pi(L^{(k)}_{\ell + 1})$ is strictly increasing on $\mathbb{N}$. -/
theorem strictMono_singleTuranDensity_ladder {k : ℕ} (hk : 3 ≤ k) :
    StrictMono (fun n : ℕ ↦ singleTuranDensity (ladder (by omega : 1 ≤ k) (n + 1))) := by
  have hk1 : 1 ≤ k := by omega
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  induction n with
  | zero =>
      rw [singleTuranDensity_eq_zero_of_isPartite (isPartite_ladder_one hk1)]
      have hpos : (0 : ℝ) < (k.factorial : ℝ) / (k : ℝ) ^ k := by positivity
      exact lt_of_lt_of_le hpos
        (factorial_div_pow_le_singleTuranDensity_of_not_isPartite hk1
          (not_isPartite_ladder_two hk))
  | succ m ih =>
      exact singleTuranDensity_ladder_succ_of_prev hk ih

/-- Uniform upper bound $\pi(L^{(k)}_\ell) \le \pi(K^{(k)}_{2(k - 1) + 1}) < 1$ for all $k \ge 2$
and $\ell \in \mathbb{N}$, obtained by embedding $L^{(k)}_\ell$ into the $(\ell + 1)$-blow-up of
$K^{(k)}_{2(k - 1) + 1}$. -/
theorem singleTuranDensity_ladder_le_complete {k : ℕ} (hk : 2 ≤ k) (ℓ : ℕ) :
    singleTuranDensity (ladder (by omega : 1 ≤ k) ℓ) ≤
      singleTuranDensity (complete k (Fin (2 * (k - 1) + 1))) := by
  calc singleTuranDensity (ladder (by omega : 1 ≤ k) ℓ)
      ≤ singleTuranDensity ((complete k (Fin (2 * (k - 1) + 1))).uniformBlowup (ℓ + 1)) :=
        singleTuranDensity_mono_of_embeds (ladder_embeds_uniformBlowup_complete hk ℓ)
    _ = singleTuranDensity (complete k (Fin (2 * (k - 1) + 1))) :=
        singleTuranDensity_uniformBlowup _ (Nat.succ_pos ℓ)

/-- Strict upper bound $\pi(K^{(k)}_{2(k - 1) + 1}) < 1$ for all $k \ge 2$. -/
private lemma singleTuranDensity_complete_two_mul_lt_one {k : ℕ} (hk : 2 ≤ k) :
    singleTuranDensity (complete k (Fin (2 * (k - 1) + 1))) < 1 := by
  have hnum_le : singleTuranNumber (complete k (Fin (2 * (k - 1) + 1))) (2 * (k - 1) + 1) ≤
      (2 * (k - 1) + 1).choose k - 1 := by
    rw [singleTuranNumber_def, turanNumber_def]
    refine Finset.sup_le fun H hH ↦ ?_
    rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH
    have hcard_le : #H.edges ≤ (2 * (k - 1) + 1).choose k := by
      simpa [Fintype.card_fin] using H.card_edges_le
    have hne : #H.edges ≠ (2 * (k - 1) + 1).choose k := by
      intro hEq
      apply hH
      have heq_edges : H.edges = (complete k (Fin (2 * (k - 1) + 1))).edges := by
        refine eq_of_subset_of_card_le (fun e he ↦ mem_edges_complete.mpr (H.edge_card e he)) ?_
        rw [card_edges_complete, Fintype.card_fin, hEq]
      refine embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id, isHom_iff.mpr fun e he
        ↦ ?_⟩⟩
      simpa [heq_edges] using he
    omega
  have hk_le : k ≤ 2 * (k - 1) + 1 := by omega
  have hchoose_pos : (0 : ℝ) < ((2 * (k - 1) + 1).choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk_le)
  have hchoose_ge : 1 ≤ (2 * (k - 1) + 1).choose k := Nat.choose_pos hk_le
  calc singleTuranDensity (complete k (Fin (2 * (k - 1) + 1)))
      ≤ (singleTuranNumber (complete k (Fin (2 * (k - 1) + 1))) (2 * (k - 1) + 1) : ℝ) /
          ((2 * (k - 1) + 1).choose k : ℝ) :=
        singleTuranDensity_le_singleTuranNumber_div_choose _ hk_le
    _ ≤ (((2 * (k - 1) + 1).choose k - 1 : ℕ) : ℝ) / ((2 * (k - 1) + 1).choose k : ℝ) := by
        gcongr
    _ < 1 := by
        rw [div_lt_one hchoose_pos, Nat.cast_sub hchoose_ge, Nat.cast_one]
        linarith

/-- Strict upper bound $\pi(L^{(k)}_\ell) < 1$ for all $k \ge 2$ and $\ell \in \mathbb{N}$. -/
theorem singleTuranDensity_ladder_lt_one {k : ℕ} (hk : 2 ≤ k) (ℓ : ℕ) :
    singleTuranDensity (ladder (by omega : 1 ≤ k) ℓ) < 1 :=
  lt_of_le_of_lt (singleTuranDensity_ladder_le_complete hk ℓ)
    (singleTuranDensity_complete_two_mul_lt_one hk)

/-- The limiting ladder Turán density $\alpha^{(k)} := \sup_{n \in \mathbb{N}} \pi(L^{(k)}_{n + 1})$
for $k \ge 3$ (and defined for all $k \ge 1$). -/
noncomputable def alpha {k : ℕ} (hk : 1 ≤ k) : ℝ :=
  sSup (Set.range fun n : ℕ ↦ singleTuranDensity (ladder hk (n + 1)))

/-- Definitional unfolding of `alpha hk`. -/
lemma alpha_def {k : ℕ} (hk : 1 ≤ k) :
    alpha hk = sSup (Set.range fun n : ℕ ↦ singleTuranDensity (ladder hk (n + 1))) := by rfl

private lemma bddAbove_range_ladder_density {k : ℕ} (hk : 1 ≤ k) :
    BddAbove (Set.range fun n : ℕ ↦ singleTuranDensity (ladder hk (n + 1))) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact singleTuranDensity_le_one _⟩

/-- **Part I (convergence to $\alpha^{(k)}$)**: for every $k \ge 3$,
$\lim_{n \to \infty} \pi(L^{(k)}_{n + 1}) = \alpha^{(k)}$. -/
theorem tendsto_singleTuranDensity_ladder_alpha {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ ↦ singleTuranDensity (ladder (by omega : 1 ≤ k) (n + 1)))
      atTop (nhds (alpha (by omega : 1 ≤ k))) :=
  tendsto_atTop_ciSup (strictMono_singleTuranDensity_ladder hk).monotone
    (bddAbove_range_ladder_density (by omega : 1 ≤ k))

/-- **Part I (strict inequality below $\alpha^{(k)}$)**: for every $k \ge 3$ and every $n \in
  \mathbb{N}$,
$\pi(L^{(k)}_{n + 1}) < \alpha^{(k)}$. -/
theorem singleTuranDensity_ladder_lt_alpha {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    singleTuranDensity (ladder (by omega : 1 ≤ k) (n + 1)) < alpha (by omega : 1 ≤ k) := by
  have hmono := strictMono_singleTuranDensity_ladder hk
  have hbdd := bddAbove_range_ladder_density (by omega : 1 ≤ k)
  calc singleTuranDensity (ladder (by omega : 1 ≤ k) (n + 1))
      < singleTuranDensity (ladder (by omega : 1 ≤ k) (n + 2)) := hmono (Nat.lt_succ_self n)
    _ ≤ alpha (by omega : 1 ≤ k) := le_ciSup hbdd (n + 1)

/-- Positivity $\alpha^{(k)} > 0$ for every $k \ge 3$. -/
theorem alpha_pos {k : ℕ} (hk : 3 ≤ k) : 0 < alpha (by omega : 1 ≤ k) := by
  have hk1 : 1 ≤ k := by omega
  calc (0 : ℝ)
      = singleTuranDensity (ladder hk1 1) :=
        (singleTuranDensity_eq_zero_of_isPartite (isPartite_ladder_one hk1)).symm
    _ < alpha hk1 := singleTuranDensity_ladder_lt_alpha hk 0

/-- Strict upper bound $\alpha^{(k)} < 1$ for every $k \ge 3$. -/
theorem alpha_lt_one {k : ℕ} (hk : 3 ≤ k) : alpha (by omega : 1 ≤ k) < 1 := by
  have hk1 : 1 ≤ k := by omega
  have hle : alpha hk1 ≤ singleTuranDensity (complete k (Fin (2 * (k - 1) + 1))) :=
    ciSup_le fun n ↦ singleTuranDensity_ladder_le_complete (by omega : 2 ≤ k) (n + 1)
  exact lt_of_le_of_lt hle (singleTuranDensity_complete_two_mul_lt_one (by omega : 2 ≤ k))

end AlphaLimit

end Papers.arxiv_2405_08239
