import Mathlib

open scoped BigOperators

namespace LevProof

theorem gapA_card (n r δ : ℕ) :
    (((Finset.Icc 1 (n - 1)).powersetCard r).filter fun T => δ ∈ T ∧ ∀ t ∈ T, δ ≤ t).card ≤
      Nat.choose (n - δ - 1) (r - 1) := by
  have h : (((Finset.Icc 1 (n - 1)).powersetCard r).filter fun T =>
      δ ∈ T ∧ ∀ t ∈ T, δ ≤ t).card ≤
      ((Finset.Icc (δ + 1) (n - 1)).powersetCard (r - 1)).card := by
    refine Finset.card_le_card_of_injOn (fun T => T.erase δ) ?_ ?_
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
      obtain ⟨⟨hsub, hcard⟩, hδ, hmin⟩ := hT
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨hne, hxT⟩ := Finset.mem_erase.mp hx
        have h1 := Finset.mem_Icc.mp (hsub hxT)
        have h2 := hmin x hxT
        rw [Finset.mem_Icc]
        omega
      · rw [Finset.card_erase_of_mem hδ, hcard]
    · intro T1 h1 T2 h2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
      have heq' : T1.erase δ = T2.erase δ := heq
      calc T1 = insert δ (T1.erase δ) := (Finset.insert_erase h1.2.1).symm
        _ = insert δ (T2.erase δ) := by rw [heq']
        _ = T2 := Finset.insert_erase h2.2.1
  rw [Finset.card_powersetCard, Nat.card_Icc] at h
  have e : n - 1 + 1 - (δ + 1) = n - δ - 1 := by omega
  rwa [e] at h

theorem gapB_card (n r δ : ℕ) :
    (((Finset.Icc 1 (n - 1)).powersetCard r).filter fun T =>
      n - δ ∈ T ∧ ∀ t ∈ T, t ≤ n - δ).card ≤
      Nat.choose (n - δ - 1) (r - 1) := by
  have h : (((Finset.Icc 1 (n - 1)).powersetCard r).filter fun T =>
      n - δ ∈ T ∧ ∀ t ∈ T, t ≤ n - δ).card ≤
      ((Finset.Icc 1 (n - δ - 1)).powersetCard (r - 1)).card := by
    refine Finset.card_le_card_of_injOn (fun T => T.erase (n - δ)) ?_ ?_
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
      obtain ⟨⟨hsub, hcard⟩, hδ, hmax⟩ := hT
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨hne, hxT⟩ := Finset.mem_erase.mp hx
        have h1 := Finset.mem_Icc.mp (hsub hxT)
        have h2 := hmax x hxT
        rw [Finset.mem_Icc]
        omega
      · rw [Finset.card_erase_of_mem hδ, hcard]
    · intro T1 h1 T2 h2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
      have heq' : T1.erase (n - δ) = T2.erase (n - δ) := heq
      calc T1 = insert (n - δ) (T1.erase (n - δ)) := (Finset.insert_erase h1.2.1).symm
        _ = insert (n - δ) (T2.erase (n - δ)) := by rw [heq']
        _ = T2 := Finset.insert_erase h2.2.1
  rw [Finset.card_powersetCard, Nat.card_Icc] at h
  have e : n - δ - 1 + 1 - 1 = n - δ - 1 := by omega
  rwa [e] at h

theorem gapC_card (n r δ : ℕ) (hδ : 1 ≤ δ) :
    (((Finset.Icc 1 (n - 1)).powersetCard r).filter fun T =>
      ∃ a ∈ T, a + δ ∈ T ∧ ∀ t ∈ T, t ≤ a ∨ a + δ ≤ t).card ≤
      (r - 1) * Nat.choose (n - δ - 1) (r - 1) := by
  classical
  have hP : (((Finset.Icc 1 (n - δ - 1)).powersetCard (r - 1)).sigma
      (fun U : Finset ℕ => U)).card = (r - 1) * Nat.choose (n - δ - 1) (r - 1) := by
    rw [Finset.card_sigma, Finset.sum_congr rfl (fun U hU => (Finset.mem_powersetCard.mp hU).2),
      Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Nat.card_Icc]
    have e1 : n - δ - 1 + 1 - 1 = n - δ - 1 := by omega
    rw [e1, mul_comm]
  have hsub : (((Finset.Icc 1 (n - 1)).powersetCard r).filter fun T =>
      ∃ a ∈ T, a + δ ∈ T ∧ ∀ t ∈ T, t ≤ a ∨ a + δ ≤ t) ⊆
      (((Finset.Icc 1 (n - δ - 1)).powersetCard (r - 1)).sigma (fun U : Finset ℕ => U)).image
        (fun p : (Σ _ : Finset ℕ, ℕ) => (Finset.Icc 1 (n - 1)).filter fun x =>
          (x ≤ p.2 ∧ x ∈ p.1) ∨ (p.2 + δ ≤ x ∧ x - δ ∈ p.1)) := by
    intro T hT
    obtain ⟨hTb, a, ha, hb, hgap⟩ := Finset.mem_filter.mp hT
    obtain ⟨hTs, hTc⟩ := Finset.mem_powersetCard.mp hTb
    have hrange : ∀ t ∈ T, 1 ≤ t ∧ t ≤ n - 1 := fun t ht => Finset.mem_Icc.mp (hTs ht)
    have ha1 := hrange a ha
    have hb1 := hrange (a + δ) hb
    obtain ⟨U, hUdef⟩ : ∃ U : Finset ℕ, U = (Finset.Icc 1 (n - δ - 1)).filter fun u =>
        (u ≤ a ∧ u ∈ T) ∨ (a < u ∧ u + δ ∈ T) := ⟨_, rfl⟩
    have hU : ∀ u, u ∈ U ↔
        (1 ≤ u ∧ u ≤ n - δ - 1) ∧ ((u ≤ a ∧ u ∈ T) ∨ (a < u ∧ u + δ ∈ T)) := by
      intro u
      rw [hUdef, Finset.mem_filter, Finset.mem_Icc]
    have hUsub : U ⊆ Finset.Icc 1 (n - δ - 1) := by
      rw [hUdef]
      exact Finset.filter_subset _ _
    have hUcard : U.card = r - 1 := by
      have hbij : U.card = (T.erase (a + δ)).card := by
        refine Finset.card_nbij' (fun u => if u ≤ a then u else u + δ)
          (fun t => if t ≤ a then t else t - δ) ?_ ?_ ?_ ?_
        · intro u hu
          obtain ⟨⟨h1, h2⟩, h3⟩ := (hU u).mp hu
          show (if u ≤ a then u else u + δ) ∈ (T.erase (a + δ) : Finset ℕ)
          rw [Finset.mem_erase]
          split_ifs with hc
          · refine ⟨by omega, ?_⟩
            rcases h3 with h3 | h3
            · exact h3.2
            · exact absurd hc (by have := h3.1; omega)
          · refine ⟨by omega, ?_⟩
            rcases h3 with h3 | h3
            · exact absurd h3.1 hc
            · exact h3.2
        · intro t ht
          obtain ⟨hne, htT⟩ := Finset.mem_erase.mp ht
          have ht1 := hrange t htT
          have hg := hgap t htT
          show (if t ≤ a then t else t - δ) ∈ U
          rw [hU]
          split_ifs with hc
          · exact ⟨⟨ht1.1, by omega⟩, Or.inl ⟨hc, htT⟩⟩
          · have hx : t - δ + δ = t := by omega
            refine ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, ?_⟩⟩
            rw [hx]
            exact htT
        · intro u hu
          obtain ⟨⟨h1, h2⟩, h3⟩ := (hU u).mp hu
          dsimp only
          split_ifs <;> omega
        · intro t ht
          obtain ⟨hne, htT⟩ := Finset.mem_erase.mp ht
          have hg := hgap t htT
          dsimp only
          split_ifs <;> omega
      rw [hbij, Finset.card_erase_of_mem hb, hTc]
    have haU : a ∈ U := (hU a).mpr ⟨⟨ha1.1, by omega⟩, Or.inl ⟨le_refl a, ha⟩⟩
    refine Finset.mem_image.mpr ⟨⟨U, a⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      exact ⟨Finset.mem_powersetCard.mpr ⟨hUsub, hUcard⟩, haU⟩
    · show ((Finset.Icc 1 (n - 1)).filter fun x =>
        (x ≤ a ∧ x ∈ U) ∨ (a + δ ≤ x ∧ x - δ ∈ U)) = T
      ext x
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hx | hx⟩
        · obtain ⟨hxa, hxU⟩ := hx
          rcases ((hU x).mp hxU).2 with h | h
          · exact h.2
          · exact absurd h.1 (by omega)
        · obtain ⟨hxa, hxU⟩ := hx
          have hxe : x - δ + δ = x := by omega
          rcases ((hU (x - δ)).mp hxU).2 with h | h
          · have h1 := h.1
            have hxeq : x = a + δ := by omega
            rw [hxeq]
            exact hb
          · have h2 := h.2
            rw [hxe] at h2
            exact h2
      · intro hxT
        have hx1 := hrange x hxT
        refine ⟨hx1, ?_⟩
        rcases hgap x hxT with h | h
        · left
          exact ⟨h, (hU x).mpr ⟨⟨hx1.1, by omega⟩, Or.inl ⟨h, hxT⟩⟩⟩
        · right
          refine ⟨h, (hU (x - δ)).mpr ⟨⟨by omega, by omega⟩, ?_⟩⟩
          by_cases hxe : x = a + δ
          · left
            have hxa : x - δ = a := by omega
            rw [hxa]
            exact ⟨le_refl a, ha⟩
          · right
            have hxd : x - δ + δ = x := by omega
            rw [hxd]
            exact ⟨by omega, hxT⟩
  calc (((Finset.Icc 1 (n - 1)).powersetCard r).filter fun T =>
        ∃ a ∈ T, a + δ ∈ T ∧ ∀ t ∈ T, t ≤ a ∨ a + δ ≤ t).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = (r - 1) * Nat.choose (n - δ - 1) (r - 1) := hP

theorem gap_cover (n r h : ℕ) (hr : 1 ≤ r) (T : Finset ℕ)
    (hT : T ∈ (Finset.Icc 1 (n - 1)).powersetCard r)
    (hbad : ∃ a ∈ insert 0 (insert n T), ∃ b ∈ insert 0 (insert n T), a < b ∧ b - a < h) :
    ∃ δ, (1 ≤ δ ∧ δ ≤ h - 1 ∧ δ < n) ∧
      ((δ ∈ T ∧ ∀ t ∈ T, δ ≤ t) ∨ (n - δ ∈ T ∧ ∀ t ∈ T, t ≤ n - δ) ∨
        (∃ a ∈ T, a + δ ∈ T ∧ ∀ t ∈ T, t ≤ a ∨ a + δ ≤ t)) := by
  obtain ⟨hTs, hTc⟩ := Finset.mem_powersetCard.mp hT
  have hrange : ∀ t ∈ T, 1 ≤ t ∧ t ≤ n - 1 := fun t ht => Finset.mem_Icc.mp (hTs ht)
  obtain ⟨a, ha, b, hb, hab, hlt⟩ := hbad
  obtain ⟨c, hcS, hcb, hca, hmax⟩ : ∃ c, c ∈ insert 0 (insert n T) ∧ c < b ∧ a ≤ c ∧
      ∀ s ∈ insert 0 (insert n T), s < b → s ≤ c := by
    have hne : ((insert 0 (insert n T)).filter fun s => s < b).Nonempty :=
      ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩⟩
    have hm := Finset.mem_filter.mp (Finset.max'_mem _ hne)
    exact ⟨_, hm.1, hm.2, Finset.le_max' _ a (Finset.mem_filter.mpr ⟨ha, hab⟩),
      fun s hs hsb => Finset.le_max' _ s (Finset.mem_filter.mpr ⟨hs, hsb⟩)⟩
  have hTmem : ∀ t ∈ T, t ∈ insert 0 (insert n T) := fun t ht =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
  obtain ⟨t0, ht0⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  have ht0r := hrange t0 ht0
  rw [Finset.mem_insert, Finset.mem_insert] at hcS hb
  rcases hcS with hc0 | hcn | hcT
  · rcases hb with hb0 | hbn | hbT
    · omega
    · have h1 := hmax t0 (hTmem t0 ht0) (by omega)
      omega
    · have hbr := hrange b hbT
      refine ⟨b, ⟨by omega, by omega, by omega⟩, Or.inl ⟨hbT, ?_⟩⟩
      intro t ht
      by_contra hlt'
      have h1 := hmax t (hTmem t ht) (by omega)
      have h2 := hrange t ht
      omega
  · rcases hb with hb0 | hbn | hbT
    · omega
    · omega
    · have hbr := hrange b hbT
      omega
  · have hcr := hrange c hcT
    rcases hb with hb0 | hbn | hbT
    · omega
    · refine ⟨n - c, ⟨by omega, by omega, by omega⟩, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
      · have e : n - (n - c) = c := by omega
        rw [e]
        exact hcT
      · intro t ht
        have h2 := hrange t ht
        have h1 := hmax t (hTmem t ht) (by omega)
        omega
    · have hbr := hrange b hbT
      refine ⟨b - c, ⟨by omega, by omega, by omega⟩, Or.inr (Or.inr ⟨c, hcT, ?_, ?_⟩)⟩
      · have e : c + (b - c) = b := by omega
        rw [e]
        exact hbT
      · intro t ht
        by_cases htb : t < b
        · left
          exact hmax t (hTmem t ht) htb
        · right
          omega

def gapD (n r δ : ℕ) : Finset (Finset ℕ) :=
  (((Finset.Icc 1 (n - 1)).powersetCard r).filter fun T => δ ∈ T ∧ ∀ t ∈ T, δ ≤ t) ∪
    ((((Finset.Icc 1 (n - 1)).powersetCard r).filter fun T =>
        n - δ ∈ T ∧ ∀ t ∈ T, t ≤ n - δ) ∪
      (((Finset.Icc 1 (n - 1)).powersetCard r).filter fun T =>
        ∃ a ∈ T, a + δ ∈ T ∧ ∀ t ∈ T, t ≤ a ∨ a + δ ≤ t))

theorem gapD_card (n r δ : ℕ) (hr : 1 ≤ r) (hδ : 1 ≤ δ) :
    (gapD n r δ).card ≤ (r + 1) * Nat.choose (n - δ - 1) (r - 1) := by
  unfold gapD
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_left (Finset.card_union_le _ _) _).trans ?_
  refine (Nat.add_le_add (gapA_card n r δ)
    (Nat.add_le_add (gapB_card n r δ) (gapC_card n r δ hδ))).trans (le_of_eq ?_)
  calc Nat.choose (n - δ - 1) (r - 1) +
        (Nat.choose (n - δ - 1) (r - 1) + (r - 1) * Nat.choose (n - δ - 1) (r - 1))
      = (r - 1 + 1 + 1) * Nat.choose (n - δ - 1) (r - 1) := by ring
    _ = (r + 1) * Nat.choose (n - δ - 1) (r - 1) := by rw [Nat.sub_add_cancel hr]

theorem gap_first_nat (n r h : ℕ) (hr : 1 ≤ r) :
    (((Finset.Icc 1 (n - 1)).powersetCard r).filter fun T =>
        ∃ a ∈ insert 0 (insert n T), ∃ b ∈ insert 0 (insert n T), a < b ∧ b - a < h).card ≤
      (r + 1) * ∑ δ ∈ Finset.Icc 1 (h - 1),
        (if δ < n then Nat.choose (n - δ - 1) (r - 1) else 0) := by
  have hsub : (((Finset.Icc 1 (n - 1)).powersetCard r).filter fun T =>
      ∃ a ∈ insert 0 (insert n T), ∃ b ∈ insert 0 (insert n T), a < b ∧ b - a < h) ⊆
      ((Finset.Icc 1 (h - 1)).filter fun δ => δ < n).biUnion (gapD n r) := by
    intro T hT
    obtain ⟨hTb, hbad⟩ := Finset.mem_filter.mp hT
    obtain ⟨δ, ⟨h1, h2, h3⟩, hcase⟩ := gap_cover n r h hr T hTb hbad
    refine Finset.mem_biUnion.mpr
      ⟨δ, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩, ?_⟩
    unfold gapD
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter]
    rcases hcase with hc | hc | hc
    · exact Or.inl ⟨hTb, hc⟩
    · exact Or.inr (Or.inl ⟨hTb, hc⟩)
    · exact Or.inr (Or.inr ⟨hTb, hc⟩)
  calc (((Finset.Icc 1 (n - 1)).powersetCard r).filter fun T =>
        ∃ a ∈ insert 0 (insert n T), ∃ b ∈ insert 0 (insert n T), a < b ∧ b - a < h).card
      ≤ (((Finset.Icc 1 (h - 1)).filter fun δ => δ < n).biUnion (gapD n r)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ δ ∈ (Finset.Icc 1 (h - 1)).filter (fun δ => δ < n), (gapD n r δ).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ δ ∈ (Finset.Icc 1 (h - 1)).filter (fun δ => δ < n),
          (r + 1) * Nat.choose (n - δ - 1) (r - 1) := by
        refine Finset.sum_le_sum fun δ hδ => ?_
        exact gapD_card n r δ hr (Finset.mem_Icc.mp (Finset.mem_filter.mp hδ).1).1
    _ = (r + 1) * ∑ δ ∈ Finset.Icc 1 (h - 1),
          (if δ < n then Nat.choose (n - δ - 1) (r - 1) else 0) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun δ _ => ?_
        split_ifs <;> simp

theorem gap_first (n r h : ℕ) (hr : 1 ≤ r) :
    ((((Finset.Icc 1 (n - 1)).powersetCard r).filter fun T =>
        ∃ a ∈ insert 0 (insert n T), ∃ b ∈ insert 0 (insert n T), a < b ∧ b - a < h).card : ℝ) ≤
      ((r : ℝ) + 1) * ∑ δ ∈ Finset.Icc 1 (h - 1),
        (if δ < n then (Nat.choose (n - δ - 1) (r - 1) : ℝ) else 0) := by
  have h1 := (Nat.cast_le (α := ℝ)).mpr (gap_first_nat n r h hr)
  push_cast at h1
  exact h1

theorem gap_second (n r h : ℕ) (hr : 1 ≤ r) :
    ((r : ℝ) + 1) * ∑ δ ∈ Finset.Icc 1 (h - 1),
        (if δ < n then (Nat.choose (n - δ - 1) (r - 1) : ℝ) else 0) ≤
      ((r : ℝ) + 1) * r * h * (n : ℝ) ^ (r - 1) / (Nat.factorial r : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hterm : ∀ δ ∈ Finset.Icc 1 (h - 1),
      (if δ < n then (Nat.choose (n - δ - 1) k : ℝ) else 0) ≤
        (n : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    intro δ _
    split_ifs with hδ
    · refine (Nat.choose_le_pow_div k (n - δ - 1)).trans ?_
      have hle : ((n - δ - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - δ - 1 ≤ n)
      gcongr
    · positivity
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [Nat.card_Icc, nsmul_eq_mul] at hsum
  have hh : ((h - 1 + 1 - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast (by omega : h - 1 + 1 - 1 ≤ h)
  have hb : (0 : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := by positivity
  have h2 : ∑ δ ∈ Finset.Icc 1 (h - 1),
      (if δ < n then (Nat.choose (n - δ - 1) k : ℝ) else 0) ≤
      (h : ℝ) * ((n : ℝ) ^ k / (Nat.factorial k : ℝ)) :=
    hsum.trans (mul_le_mul_of_nonneg_right hh hb)
  have hkpos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by positivity
  refine (mul_le_mul_of_nonneg_left h2 hpos).trans (le_of_eq ?_)
  rw [hfac]
  push_cast
  field_simp

end LevProof
