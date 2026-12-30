/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.ColoredSpheres.Cabling.Charts

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 180000

/-! §4.5. The boundary test. The charts of the detection theorem
are supplied by the boundary components of the sphere and by the
primitive of the canonical form. -/
noncomputable section
namespace LeanK6.PeriodMaps.Harmonic
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Canonical Cochain Detection

section Block
variable {m : ℕ} (hn : 5 ≤ m+1) (p : Pairs (m+1)) (i : p.index)

theorem component_same (h : (0 : Fin (m+1)) ∈ p.selected.cut i) :
    (component hn p i).val = p.selected.cut i := by
  unfold component
  exact congrArg Subtype.val (dite_eq_left h)

theorem component_other (h : (0 : Fin (m+1)) ∉ p.selected.cut i) :
    (component hn p i).val = (p.selected.cut i)ᶜ := by
  unfold component
  exact congrArg Subtype.val (dite_eq_right h)

/-- The disk of the component of a pair is the round disk around the
pair or around its complement, and no braid is used. -/
theorem straight_block (hp : Consecutive p) :
    (position rfl (component hn p i)).braid = 1 ∧
    ((0 : Fin (m+1)) ∈ p.selected.cut i → small rfl (component hn p i) = m-1 ∧
      ∀ x : Fin (m+1), x ∉ p.selected.cut i ↔ (position rfl (component hn p i)).a < x.val ∧
        x.val ≤ (position rfl (component hn p i)).a+small rfl (component hn p i)) ∧
    ((0 : Fin (m+1)) ∉ p.selected.cut i → small rfl (component hn p i) = 2 ∧
      ∀ x : Fin (m+1), x ∈ p.selected.cut i ↔ (position rfl (component hn p i)).a < x.val ∧
        x.val ≤ (position rfl (component hn p i)).a+small rfl (component hn p i)) := by
  have two := p.selected.pair i
  have total := strands_card rfl (component hn p i)
  by_cases hz : (0 : Fin (m+1)) ∈ p.selected.cut i
  · have hv := component_same hn p i hz
    have size : small rfl (component hn p i) = m-1 := by
      unfold small
      rw [hv,two] at total
      omega
    obtain ⟨b,hb⟩ := (hp i).1 0 hz rfl
    have st := (position rfl (component hn p i)).straight b fun k => by
      change _ ↔ b ≤ k.val ∧ k.val < b+small rfl (component hn p i)
      rw [mem_strands,hv,hb,size]
      change b < k.val+1 ∧ k.val+1 ≤ b+(m+1-2) ↔ _
      omega
    refine ⟨st.2,fun _ => ⟨size,fun x => ?_⟩,fun h => absurd hz h⟩
    rw [st.1,size,hb]
    omega
  · have hv := component_other hn p i hz
    have size : small rfl (component hn p i) = 2 := by
      unfold small
      rw [hv,Finset.card_compl,two,Fintype.card_fin] at total
      omega
    obtain ⟨b,hb⟩ := (hp i).2 fun z hz' h0 => hz ((Fin.ext h0 : z = 0) ▸ hz')
    have st := (position rfl (component hn p i)).straight b fun k => by
      change _ ↔ b ≤ k.val ∧ k.val < b+small rfl (component hn p i)
      rw [mem_strands,hv,Finset.mem_compl,not_not,hb,size]
      change b < k.val+1 ∧ k.val+1 ≤ b+2 ↔ _
      omega
    refine ⟨st.2,fun h => absurd h hz,fun _ => ⟨size,fun x => ?_⟩⟩
    rw [st.1,size,hb]

end Block

variable {h : Theory} {r : ℕ} (M : TwistedSpheres h r)

theorem components_meet {m : ℕ} (hn : 5 ≤ m+1) (p : Pairs (m+1)) (hp : Consecutive p)
    (hm : 2 ≤ m) (i j : p.index) (disj : Disjoint (p.selected.cut i) (p.selected.cut j)) :
    ∃ y z, (faceMap M rfl (component hn p i) hm).map y = (faceMap M rfl (component hn p j) hm).map z := by
  obtain ⟨bi,li,ni⟩ := straight_block hn p i hp
  obtain ⟨bj,lj,nj⟩ := straight_block hn p j hp
  suffices ∃ x y x' y', M.glue (split_sum rfl (component hn p i))
      (split_place rfl (component hn p i)) x y = M.glue (split_sum rfl (component hn p j))
      (split_place rfl (component hn p j)) x' y' by
    obtain ⟨x,y,x',y',q⟩ := this
    exact ⟨(x,y),(x',y'),by rw [face_glue M _ _ hm bi,face_glue M _ _ hm bj,q]⟩
  have apart (x : Fin (m+1)) (h₁ : x ∈ p.selected.cut i) : x ∉ p.selected.cut j :=
    Finset.disjoint_left.mp disj h₁
  have si := split_sum rfl (component hn p i)
  have sj := split_sum rfl (component hn p j)
  have ai := split_place rfl (component hn p i)
  have aj := split_place rfl (component hn p j)
  by_cases hi : (0 : Fin (m+1)) ∈ p.selected.cut i
  · have hj := apart _ hi
    obtain ⟨ci,qi⟩ := li hi
    obtain ⟨cj,qj⟩ := nj hj
    have inside (x : Fin (m+1)) (h₁ : (position rfl (component hn p j)).a < x.val ∧
        x.val ≤ (position rfl (component hn p j)).a+small rfl (component hn p j)) :=
      (qi x).mp fun h₂ => apart x h₂ ((qj x).mpr h₁)
    have h₁ := inside ⟨(position rfl (component hn p j)).a+1,by omega⟩
      ⟨Nat.lt_succ_self _,by change _+1 ≤ _; omega⟩
    have h₂ := inside ⟨(position rfl (component hn p j)).a+2,by omega⟩
      ⟨by change _ < _+2; omega,by change _+2 ≤ _; omega⟩
    change _ < _+1 ∧ _+1 ≤ _ at h₁
    change _ < _+2 ∧ _+2 ≤ _ at h₂
    exact meet_nested M si sj ai aj (by omega) (by omega) (by omega) (big_two _ _) (small_two _ _)
  · obtain ⟨ci,qi⟩ := ni hi
    by_cases hj : (0 : Fin (m+1)) ∈ p.selected.cut j
    · obtain ⟨cj,qj⟩ := lj hj
      have inside (x : Fin (m+1)) (h₁ : (position rfl (component hn p i)).a < x.val ∧
          x.val ≤ (position rfl (component hn p i)).a+small rfl (component hn p i)) :=
        (qj x).mp (apart x ((qi x).mpr h₁))
      have h₁ := inside ⟨(position rfl (component hn p i)).a+1,by omega⟩
        ⟨Nat.lt_succ_self _,by change _+1 ≤ _; omega⟩
      have h₂ := inside ⟨(position rfl (component hn p i)).a+2,by omega⟩
        ⟨by change _ < _+2; omega,by change _+2 ≤ _; omega⟩
      change _ < _+1 ∧ _+1 ≤ _ at h₁
      change _ < _+2 ∧ _+2 ≤ _ at h₂
      obtain ⟨x,y,x',y',q⟩ := meet_nested M sj si aj ai (by omega) (by omega) (by omega)
        (big_two _ _) (small_two _ _)
      exact ⟨x',y',x,y,q.symm⟩
    · obtain ⟨cj,qj⟩ := nj hj
      have never (x : Fin (m+1)) (h₁ : (position rfl (component hn p i)).a < x.val ∧
          x.val ≤ (position rfl (component hn p i)).a+small rfl (component hn p i)) :=
        mt (qj x).mpr (apart x ((qi x).mpr h₁))
      have h₁ := never ⟨(position rfl (component hn p i)).a+1,by omega⟩
        ⟨Nat.lt_succ_self _,by change _+1 ≤ _; omega⟩
      have h₂ := never ⟨(position rfl (component hn p i)).a+2,by omega⟩
        ⟨by change _ < _+2; omega,by change _+2 ≤ _; omega⟩
      change ¬(_ < _+1 ∧ _+1 ≤ _) at h₁
      change ¬(_ < _+2 ∧ _+2 ≤ _) at h₂
      by_cases lt : (position rfl (component hn p i)).a ≤ (position rfl (component hn p j)).a
      · exact meet_disjoint M si sj ai aj (by omega) (small_two _ _) (small_two _ _) (by omega)
      · obtain ⟨x,y,x',y',q⟩ := meet_disjoint M sj si aj ai (by omega) (small_two _ _)
          (small_two _ _) (by omega)
        exact ⟨x',y',x,y,q.symm⟩

section Charts
variable {m n : ℕ} (e : m+1 = n) (hn : 5 ≤ n) {J : Type} [Group J] (π : Twisted m r →* J)
  (onto : Function.Surjective π) {E : Type} [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] (ρ : J →* Module.End ℂ E) (hρ : Semisimple ρ)

/-- The canonical form of a class on a component. -/
def componentForm (d : Partition n) : H1 (ρ.comp (faceIncl e d π)) →ₗ[ℂ]
    M.X (big e d) × M.X (small e d) → M.X (big e d) × M.X (small e d) → E :=
  (h.form (h.prod (M.str _ (big_two e d)) (M.str _ (small_two e d)))
    ((ρ.comp (faceIncl e d π)).comp (faceNode r e d).clutch)).comp
      (restrict (ρ.comp (faceIncl e d π)) (faceNode r e d).clutch)

/-- §4.1. The canonical form of the restriction is the restriction of the
canonical form. -/
theorem component_natural (hm : 2 ≤ m) (hs : Semisimple (ρ.comp π)) (d : Partition n) (z : Z ρ)
    (x y : M.X (big e d) × M.X (small e d)) :
    h.form (M.str m hm) (ρ.comp π) (Submodule.Quotient.mk (resZ ρ π z))
        ((faceMap M e d hm).map x) ((faceMap M e d hm).map y) =
      componentForm M e π ρ d (restrict ρ (faceIncl e d π) (Submodule.Quotient.mk z)) x y :=
  (h.pull (face_alg M e d hm) (ρ.comp π) hs (Submodule.Quotient.mk (resZ ρ π z)) x y).symm

include M onto hρ in
theorem exists_charts : Nonempty (Detection.BoundaryCharts hn ρ fun d => faceIncl e d π) := by
  subst e
  have hm : 2 ≤ m := by omega
  have hs : Semisimple (ρ.comp π) := hρ.onto onto
  have hp := consecutive_consecutive hn
  choose F hF dF using fun z : Z ρ => h.deck (M.str m hm) (ρ.comp π) hs (resZ ρ π z)
  have still (z : Z ρ) (g : Twisted m r) (hg : π g = 1) (x : M.X m) : F z (g • x) = F z x := by
    rw [dF]
    change (rep ρ z).act (π g) (F z x) = _
    rw [hg,Period.act_one]
  exact ⟨{
    X := Descent π (M.X m)
    action := descentAction π onto (M.X m)
    Y := fun i => M.X (big rfl (component hn _ i)) × M.X (small rfl (component hn _ i))
    inh := fun i => by
      obtain ⟨x⟩ := M.exists_point _ (big_two rfl (component hn _ i))
      obtain ⟨y⟩ := M.exists_point _ (small_two rfl (component hn _ i))
      exact ⟨(x,y)⟩
    lift := fun i y => Quotient.mk (descentSetoid π (M.X m))
      ((faceMap M rfl (component hn _ i) hm).map y)
    motions := sphereMotions π onto
    meet := fun i j disj => by
      obtain ⟨y,z,q⟩ := components_meet M hn _ hp hm i j disj
      exact ⟨y,z,congrArg _ q⟩
    off := fun i a b ha hb y => by
      obtain ⟨br,l,n⟩ := straight_block hn _ i hp
      have side : ((position rfl (component hn (consecutive (m+1) hn) i)).a < a.val ∧
          a.val ≤ (position rfl (component hn (consecutive (m+1) hn) i)).a+
            small rfl (component hn (consecutive (m+1) hn) i)) ↔
          ((position rfl (component hn (consecutive (m+1) hn) i)).a < b.val ∧
          b.val ≤ (position rfl (component hn (consecutive (m+1) hn) i)).a+
            small rfl (component hn (consecutive (m+1) hn) i)) := by
        by_cases hz : (0 : Fin (m+1)) ∈ (consecutive (m+1) hn).selected.cut i
        · exact iff_of_true (((l hz).2 a).mp ha) (((l hz).2 b).mp hb)
        · exact iff_of_false (mt ((n hz).2 a).mpr ha) (mt ((n hz).2 b).mpr hb)
      obtain ⟨w,hw⟩ := chord_keeps π onto (split_sum rfl (component hn (consecutive (m+1) hn) i))
        (split_place rfl _) (small_one rfl _) a b side
      refine ⟨(w.1 • y.1,w.2 • y.2),?_⟩
      rw [hw,← face_straight rfl _ br]
      refine Eq.trans ?_ (descent_smul π onto (faceHom r rfl _ w) _).symm
      exact congrArg _ ((faceMap M rfl (component hn _ i) hm).equiv w y)
    primitive := fun z => Quotient.lift (F z) (by
      rintro x _ ⟨g,hg,rfl⟩
      exact (still z g hg x).symm)
    deck := by
      rintro z j ⟨x⟩
      obtain ⟨g,rfl⟩ := onto j
      refine (congrArg (Quotient.lift (F z) _) (descent_smul π onto g x)).trans ?_
      exact dF z g x
    boundary := fun i => componentForm M rfl π ρ (component hn _ i)
    natural := fun z i x y => (hF z _ _).trans
      (component_natural M rfl π ρ hm hs (component hn _ i) z x y) }⟩

end Charts

end LeanK6.PeriodMaps.Harmonic
end
