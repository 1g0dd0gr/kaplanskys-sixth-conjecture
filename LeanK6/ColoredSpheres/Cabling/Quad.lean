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

public import LeanK6.ColoredSpheres.Cabling.Uncut
public import LeanK6.ColoredSpheres.Cabling.Chord

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000

/-! §4.4. Every four-pointed sphere among the iterated boundary components
is a row of the central family, with its two boundary points of the real
interval. The inertia of a boundary point fixes its lift, since the
three-pointed spheres are rigid. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon Atlas
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids DiskBraids.Cable
open Harmonic
open scoped unitInterval

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)

/-- The word of a four-pointed sphere in the tree. -/
theorem exists_row (c : Disk p.length) {β : ℕ → ℕ} (hβ : Cuts β 3 p.length)
    (last : β 3 ≤ p.length-1) :
    ∃ (e₁ e₂ e₃ e₄ : List ι) (hi : hits C T 3 (tally p) (e₁,e₂,e₃,e₄)) (P : G),
      ∀ x : Twisted 3 r, D.at c (band r hβ x) =
        P * D.at (anchorOf (C := C) (T := T) (p := p) 3 hi).braid (wordBand 3 hi x) * P⁻¹ := by
  obtain ⟨v,hγ,hv⟩ := band_front (r := r) hβ
  have large := hβ.self_le le_rfl
  have g₁ := hγ.mono 0 1 (by omega) (by omega)
  have g₂ := hγ.mono 1 2 (by omega) (by omega)
  have g₃ := hγ.mono 2 3 (by omega) (by omega)
  change β 0-β 0 < β 1-β 0 at g₁
  change β 1-β 0 < β 2-β 0 at g₂
  change β 2-β 0 < β 3-β 0 at g₃
  let c₁ : Disk p.length := c * v⁻¹
  let q : List ι := shuffle p.length c₁⁻¹ p
  have lq : q.length = p.length := shuffle_length _ _
  obtain ⟨e₁,e₂,e₃,e₄,hq,l₁,l₂,l₃⟩ := split_word q g₂.le g₃.le (by omega)
  have total := congrArg List.length hq
  simp only [List.length_append] at total
  have hi : hits C T 3 (tally p) (e₁,e₂,e₃,e₄) := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · exact List.length_pos_iff.mp (by change 0 < e₁.length; omega)
    · exact List.length_pos_iff.mp (by change 0 < e₂.length; omega)
    · exact List.length_pos_iff.mp (by change 0 < e₃.length; omega)
    · exact List.length_pos_iff.mp (by change 0 < e₄.length; omega)
    · change tally (e₁ ++ (e₂ ++ (e₃ ++ e₄))) = tally p
      rw [hq]
      exact tally_perm.mpr (shuffle_perm _ _)
  let c₀ : Disk p.length := (anchorOf (C := C) (T := T) (p := p) 3 hi).braid
  have arrive : shuffle p.length c₀ q = p := by
    have k := (anchorOf (C := C) (T := T) (p := p) 3 hi).track.labels
    change shuffle p.length c₀ (e₁ ++ (e₂ ++ (e₃ ++ e₄))) = p at k
    rwa [hq] at k
  have hg : c₁ * c₀⁻¹ ∈ colored p := by
    change shuffle p.length (c₁ * c₀⁻¹) p = p
    have back : shuffle p.length c₀⁻¹ p = q := by
      apply (shuffle p.length c₀).injective
      rw [arrive,← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one]
      rfl
    rw [map_mul,Equiv.Perm.mul_apply,back]
    change shuffle p.length c₁ (shuffle p.length c₁⁻¹ p) = p
    rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl
  let g : colored p := ⟨c₁ * c₀⁻¹,hg⟩
  refine ⟨e₁,e₂,e₃,e₄,hi,law.push g,fun x => ?_⟩
  have front : D.at c (band r hβ x) = D.at c₁ (band r hγ x) := by
    have k := D.at_mul c₁ v (band r hβ x)
    rw [show c₁ * v = c from inv_mul_cancel_right c v] at k
    rw [k]
    exact congrArg (D.at c₁) (DFunLike.congr_fun hv x)
  have word : band r hγ x = wordBand 3 hi x := by
    refine DFunLike.congr_fun (band_congr hγ (word_cuts C T hi.1 (hit_length 3 hi)) ?_) x
    intro k hk
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · change β 0-β 0 = 0
      omega
    · change β 1-β 0 = e₁.length+0
      omega
    · change β 2-β 0 = e₁.length+e₂.length
      omega
    · change β 3-β 0 = e₁.length+(e₂.length+e₃.length)
      omega
  rw [front,word]
  have k := D.relabel g (conjDisk r c₀ (wordBand 3 hi x))
  have m : conjDisk r g.val (conjDisk r c₀ (wordBand 3 hi x)) = conjDisk r c₁ (wordBand 3 hi x) := by
    have h := DFunLike.congr_fun (conjDisk_mul (r := r) (c₁ * c₀⁻¹) c₀) (wordBand 3 hi x)
    rw [inv_mul_cancel_right] at h
    exact h.symm
  rw [m] at k
  exact eq_mul_inv_iff_mul_eq.mpr k.symm

variable {h : Theory} {M : TwistedSpheres h r} (K : RealChambers M)
  (sem : Semisimple (u.T.comp D.disk))

/-- The motions which come from the two three-pointed components fix the
nodal curve. -/
theorem nodal_fixed (M : TwistedSpheres h r) {a : ℕ} (ha : a < 2) {g : Twisted 3 r}
    (hg : g ∈ (clutchHom r (t := 2) (s := 2) (n := 3) (a := a) rfl ha (by omega)).range) :
    g • M.glue (t := 2) (s := 2) (n := 3) (a := a) rfl ha M.point M.point =
      M.glue (t := 2) (s := 2) (n := 3) (a := a) rfl ha M.point M.point := by
  obtain ⟨w,rfl⟩ := hg
  have k := M.glue_act (t := 2) (s := 2) (n := 3) (a := a) rfl ha (by omega) w.1 w.2 M.point M.point
  rw [M.single (w.1 • M.point),M.single (w.2 • M.point)] at k
  exact k.symm

theorem start_fixed {g : Twisted 3 r}
    (hg : g ∈ (clutchHom r (t := 2) (s := 2) (n := 3) (a := 1) rfl (by omega) (by omega)).range) :
    g • K.chamber 0 = K.chamber 0 := by
  rw [K.chamber_zero]
  exact nodal_fixed M _ hg

theorem finish_fixed {g : Twisted 3 r}
    (hg : g ∈ (clutchHom r (t := 2) (s := 2) (n := 3) (a := 0) rfl (by omega) (by omega)).range) :
    g • K.chamber 1 = K.chamber 1 := by
  rw [K.chamber_one]
  exact nodal_fixed M _ hg

/-- §4.4. The lift of the real interval, with the inertia of its ends. -/
theorem exists_endpoint {i : (pieces C T 3).index} (hi : hits C T 3 (tally p) i) :
    Nonempty (EndpointLifts ((centralRows D K sem).rows.primitive.p i)
      (fun t => (centralRows D K sem).rows.primitive.values t i)) := by
  have A := rowAt_spec D M 3 (by omega) (fourGroup r) K.chamber (K.chamber 0) sem hi
  have := fiber_finite (C := C) (T := T) (p := p) 3 hi
  let b := (rowAt D M 3 (by omega) (fourGroup r) K.chamber (K.chamber 0) i).b
  obtain ⟨F,hF,dF⟩ := h.deck (M.str 3 (by omega)) (b.T.comp (fourGroup r).symm.toMonoidHom) A.semi
    (resZ b.T (fourGroup r).symm.toMonoidHom ⟨b.period.b,b.period.cross⟩)
  exact ⟨{
    space := M.X 3
    action := MulAction.compHom (M.X 3) (fourGroup r).toMonoidHom
    lift := K.chamber
    peripheral_fix := by
      intro s
      cases s with
      | true =>
        refine finish_fixed K (g := fourGroup r (Four.one r)) ?_
        rw [four_one]
        refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ (Subgroup.inv_mem _ ?_)) (Subgroup.inv_mem _ ?_)
        all_goals exact clutch_range _ _ _ (by omega) (by omega) (by omega)
      | false =>
        refine start_fixed K (g := fourGroup r (Four.zero r)) ?_
        rw [four_zero]
        refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ (Subgroup.inv_mem _ ?_)) (Subgroup.inv_mem _ ?_)
        all_goals exact clutch_range _ _ _ (by omega) (by omega) (by omega)
    marking_fix := by
      intro j
      refine start_fixed K (g := fourGroup r (Four.rotation r j)) ?_
      rw [four_rotation,fourTurn]
      split_ifs with hj
      · exact Subgroup.inv_mem _ (clutch_range _ _ _ (by omega) (by omega) (by omega))
      · exact Subgroup.inv_mem _ (clutch_range _ _ _ (by omega) (by omega) (by omega))
    primitive := F
    deck := by
      intro g x
      have k := dF (fourGroup r g) x
      change F (fourGroup r g • x) = b.T ((fourGroup r).symm (fourGroup r g)) (F x) +
        b.period.b ((fourGroup r).symm (fourGroup r g)) at k
      rw [(fourGroup r).symm_apply_apply] at k
      exact k
    along := by
      intro t s
      rw [hF]
      change _ = (rowAt D M 3 (by omega) (fourGroup r) K.chamber (K.chamber 0) i).L (cls b.period) t -
        (rowAt D M 3 (by omega) (fourGroup r) K.chamber (K.chamber 0) i).L (cls b.period) s
      rw [A.form,h.lift_sub (M.str 3 (by omega)) (fourGroup r).symm.toMonoidHom K.chamber
        (K.chamber 0) b.T A.semi]
      rfl }⟩

variable [Fintype ι]

/-- §4.4. A four-valent vertex of the tree in the form used by the
incidence argument. -/
theorem exists_quad (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))
    (hC : ∀ i, (C i).act T.curl = 1) (φ : Twisted 3 r →* G) (c : Disk p.length) {β : ℕ → ℕ}
    (hβ : Cuts β 3 p.length) (last : β 3 ≤ p.length-1) (hφ : φ = (D.at c).comp (band r hβ)) :
    Nonempty (RawVertex C T (tally p) (centralRows D K sem).rows.primitive (u.pull φ)
      ((centralComparisons D K sem).motion hs hC)) := by
  obtain ⟨e₁,e₂,e₃,e₄,hi,P,path⟩ := exists_row D c hβ last
  have := fiber_finite (C := C) (T := T) (p := p) 3 hi
  have A := rowAt_spec D M 3 (by omega) (fourGroup r) K.chamber (K.chamber 0) sem hi
  obtain ⟨ends⟩ := exists_endpoint D K sem hi
  exact ⟨{
    e := e₁
    a := e₂
    b := e₃
    c := e₄
    ordered := hi
    iden := uncutOf u ((centralRows D K sem).b (e₁,e₂,e₃,e₄))
      (anchorOf (C := C) (T := T) (p := p) 3 hi).fiber A.fiber φ (fourGroup r).toMonoidHom
      (fourGroup r).surjective P (fun x => by
        rw [central_loop D K sem _ hi,hφ]
        exact path (fourGroup r x))
    endpoint := ends }⟩

end LeanK6.PeriodMaps.Family
end
