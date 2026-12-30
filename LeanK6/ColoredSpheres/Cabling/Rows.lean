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

public import LeanK6.ColoredSpheres.Cabling.Faces
public import LeanK6.ColoredSpheres.Cabling.Pass
public import LeanK6.Rigidity.PeriodMaps.TrackRows

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 180000

/-! §4.2. The restrictions of the class to the spheres which carry the
lists of leaves of a word. The marks of the central sphere are the lists,
the last one outside the disk. The canonical form is read along a family
of points of the universal cover of the central sphere. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Harmonic

/-- The conjugate of a representation by a linear equivalence. -/
def conjRep {G E D : Type*} [Group G] [AddCommGroup E] [Module ℂ E] [AddCommGroup D] [Module ℂ D]
    (e : E ≃ₗ[ℂ] D) (ρ : G →* Module.End ℂ E) : G →* Module.End ℂ D where
  toFun g := (e.toLinearMap.comp (ρ g)).comp e.symm.toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro x
    change e (ρ 1 (e.symm x)) = x
    rw [map_one]
    exact e.apply_symm_apply x
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change e (ρ (g*h) (e.symm x)) = e (ρ g (e.symm (e (ρ h (e.symm x)))))
    rw [map_mul,e.symm_apply_apply]
    rfl

theorem conjRep_flat {G E D : Type*} [Group G] [AddCommGroup E] [Module ℂ E] [AddCommGroup D]
    [Module ℂ D] (e : E ≃ₗ[ℂ] D) (ρ : G →* Module.End ℂ E) (g : G) (x : E) :
    e (ρ g x) = conjRep e ρ g (e x) := by
  change _ = e (ρ g (e.symm (e x)))
  rw [e.symm_apply_apply]

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type*} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}

/-- §4.1. The motions of the ordered marks in a disk as loops of the sphere:
braids which preserve the colours relabel them, the twists about
complementary disks agree, and turns of the frames act trivially. -/
structure DiskLaw (law : BraidRelations C T p u) (r : ℕ) where
  disk : Twisted p.length r →* G
  relabel : ∀ (g : colored p) (x : Twisted p.length r),
    law.push g * disk x = disk (conjDisk r g.val x) * law.push g
  complement : ∀ (c : Disk p.length) (k : ℕ), k ≤ p.length →
    disk (conjDisk r c (geo r p.length 0 k)) = disk (conjDisk r c (geo r p.length k p.length))
  read : ∀ (b : ordered p.length) (z : Torus.Wind (Fin p.length))
    (g : colored p), g.val = b.val →
      u.T (disk (QuotientGroup.mk' _ ((b,z) : Motion p.length))) = u.T (law.push g)

variable {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)

/-- The motions in the disk whose marks are labelled by c. -/
def DiskLaw.at (c : Disk p.length) : Twisted p.length r →* G := D.disk.comp (conjDisk r c)

theorem DiskLaw.at_mul (c v : Disk p.length) (x : Twisted p.length r) :
    D.at (c*v) x = D.at c (conjDisk r v x) := by
  change D.disk (conjDisk r (c*v) x) = _
  rw [conjDisk_mul]
  rfl

theorem DiskLaw.at_complement (c : Disk p.length) {k : ℕ} (hk : k ≤ p.length) :
    D.at c (geo r p.length 0 k) = D.at c (geo r p.length k p.length) := D.complement c k hk

/-- A change of the arrival path is a colour-preserving braid. -/
theorem DiskLaw.cylinder {H L : Type*} [Group H] [Group L] (Φ : H →* Twisted p.length r)
    (Ψ : L →* Twisted p.length r) (π : H →* L) {v c c' : Disk p.length}
    (key : ∀ d x, D.at d (conjDisk r v (Ψ (π x))) = D.at d (Φ x))
    (g : colored p) (hg : g.val = c' * (v * c⁻¹)) (x : H) :
    D.at c (Ψ (π x)) * law.push g⁻¹ = law.push g⁻¹ * D.at c' (Φ x) := by
  have e := D.relabel g⁻¹ (conjDisk r c' (Φ x))
  have k := key (c*v⁻¹) x
  rw [← DiskLaw.at_mul,inv_mul_cancel_right] at k
  have w : (g⁻¹ : colored p).val * c' = c * v⁻¹ := by
    change g.val⁻¹ * c' = _
    rw [hg]
    group
  have q : conjDisk r (g⁻¹ : colored p).val (conjDisk r c' (Φ x)) = conjDisk r (c*v⁻¹) (Φ x) := by
    rw [← w,conjDisk_mul]
    rfl
  rw [q] at e
  change law.push g⁻¹ * D.at c' (Φ x) = D.at (c*v⁻¹) (Φ x) * law.push g⁻¹ at e
  rw [e,k]

/-- Semisimplicity depends only on the image of the group. -/
theorem semisimple_range {A B K E : Type*} [Group A] [Group B] [Field K] [AddCommGroup E]
    [Module K E] (ρ : G →* Module.End K E) (f : A →* G) (g : B →* G)
    (h₁ : ∀ a, ∃ b, g b = f a) (h₂ : ∀ b, ∃ a, f a = g b) (h : Semisimple (ρ.comp f)) :
    Semisimple (ρ.comp g) := by
  intro W hW
  obtain ⟨U,c,hU⟩ := h W fun a x hx => by
    obtain ⟨b,hb⟩ := h₁ a
    have := hW b x hx
    change ρ (g b) x ∈ W at this
    rwa [hb] at this
  refine ⟨U,c,fun b x hx => ?_⟩
  obtain ⟨a,ha⟩ := h₂ b
  have := hU a x hx
  change ρ (f a) x ∈ U at this
  change ρ (g b) x ∈ U
  rwa [ha] at this

theorem outside_cuts (n : ℕ) : Cuts (fun a => a) (n-1) n := ⟨fun _ _ hab _ => hab,Nat.sub_le _ _⟩

/-- §4.1. The motions which keep the last mark outside the disk fill the
group of the ordered sphere, for every labelling. -/
theorem DiskLaw.outside (c : Disk p.length) (x : Twisted p.length r) :
    ∃ y, D.at c (band r (outside_cuts p.length) y) = D.disk x := by
  let R := ((D.at c).comp (band r (outside_cuts p.length))).range
  have key : ∀ x, D.at c x ∈ R := by
    have le : (⊤ : Subgroup (Twisted p.length r)) ≤ R.comap (D.at c) := by
      rw [← geo_generate,Subgroup.closure_le]
      rintro _ ⟨a,b,hab,hb,rfl⟩
      change D.at c (geo r p.length a b) ∈ R
      have mem {a b : ℕ} (hab : a < b) (hb : b ≤ p.length-1) :
          D.at c (geo r p.length a b) ∈ R :=
        ⟨geo r _ a b,congrArg (D.at c) (band_geo (outside_cuts p.length) hab hb)⟩
      rcases Nat.lt_or_ge b p.length with hn|hn
      · exact mem hab (by omega)
      · obtain rfl : b = p.length := by omega
        rw [← D.at_complement c (by omega : a ≤ p.length)]
        rcases Nat.eq_zero_or_pos a with rfl|ha
        · rw [Sphere.Geo.SphericalChart.geo_empty,map_one]; exact Subgroup.one_mem _
        · exact mem ha (by omega)
    exact fun x => le (Subgroup.mem_top x)
  obtain ⟨z,rfl⟩ := conjDisk_onto c x
  exact key z

section Row
variable {h : Theory} (M : TwistedSpheres h r) (m : ℕ) (hm : 2 ≤ m) {H X : Type} [Group H]
  (φ : H ≃* Twisted m r) (γ : X → M.X m) (x₀ : M.X m)

local notation "P" => pieces C T m
local notation "W" => fun i => invSpace (Action.src (multiAction C T m) i)
local notation "hit" => hits C T m (tally p)

/-- A restriction together with the primitive of the canonical form. -/
structure Row (u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))) (H X : Type) [Group H]
    (i : (P).index) where
  b : BasedRestriction u H (Dual ℂ (W i))
  L : H1 b.T →ₗ[ℂ] X → Dual ℂ (W i)

def Row.idle (i : (P).index) : Row (C := C) (T := T) (p := p) m u H X i where
  b := { f := 1, T := 1, fiber := 0, flat := fun _ _ => rfl }
  L := 0

theorem hit_length {i : (P).index} (hi : hit i) : (rows C T m i).length = p.length :=
  (tally_perm.mp hi.2).length_eq

/-- The clutching homomorphism of the lists of the word. -/
def wordBand {i : (P).index} (hi : hit i) : Twisted m r →* Twisted p.length r :=
  band r (word_cuts C T hi.1 (hit_length m hi))

def anchorOf {i : (P).index} (hi : hit i) : Arrival C T p m i := (exists_arrival C T p m i hi).some

def Row.active {i : (P).index} (hi : hit i) : Row (C := C) (T := T) (p := p) m u H X i :=
  let c := anchorOf (C := C) (T := T) (p := p) m hi
  let f := ((D.at c.braid).comp (wordBand m hi)).comp φ.toMonoidHom
  let b : BasedRestriction u H (Dual ℂ (W i)) :=
    { f := f
      T := conjRep c.fiber.dualMap (u.T.comp f)
      fiber := c.fiber.toLinearMap.dualMap
      flat := fun g x => conjRep_flat c.fiber.dualMap (u.T.comp f) g x }
  { b := b
    L := h.lift (M.str m hm) φ.symm.toMonoidHom γ x₀ b.T }

/-- The description of an active row. -/
structure Row.Active {i : (P).index} (hi : hit i) (R : Row (C := C) (T := T) (p := p) m u H X i) :
    Prop where
  loop : ∀ x, R.b.f x = D.at (anchorOf m hi).braid (wordBand m hi (φ x))
  fiber : R.b.fiber = (anchorOf (C := C) (T := T) (p := p) m hi).fiber.toLinearMap.dualMap
  form : R.L = h.lift (M.str m hm) φ.symm.toMonoidHom γ x₀ R.b.T
  semi : Semisimple (R.b.T.comp φ.symm.toMonoidHom)

open Classical in
def rowAt (i : (P).index) : Row (C := C) (T := T) (p := p) m u H X i :=
  if hi : hit i then Row.active D M m hm φ γ x₀ hi else Row.idle m i

theorem rowAt_idle {i : (P).index} (hi : ¬hit i) : rowAt D M m hm φ γ x₀ i = Row.idle m i :=
  dite_eq_right hi

theorem fiber_finite {i : (P).index} (hi : hit i) : FiniteDimensional ℂ (W i) :=
  Module.Finite.of_surjective (anchorOf (C := C) (T := T) (p := p) m hi).fiber.symm.toLinearMap
    (anchorOf m hi).fiber.symm.surjective

include M D in
/-- §4.1. The restriction of the block system to a sphere on the boundary. -/
theorem semisimple_at (sem : Semisimple (u.T.comp D.disk)) (hm : 2 ≤ m) {β : ℕ → ℕ}
    (hβ : Cuts β m p.length) (last : β m ≤ p.length-1) (c : Disk p.length) :
    Semisimple ((u.T.comp (D.at c)).comp (band r hβ)) := by
  let β' : Cuts β m (p.length-1) := ⟨hβ.mono,last⟩
  have q : band r hβ = (band r (outside_cuts p.length)).comp (band r β') :=
    (band_comp β' (outside_cuts p.length) hβ).symm
  rw [q,← MonoidHom.comp_assoc]
  refine M.semisimple_band hm β' _ ?_
  rw [MonoidHom.comp_assoc]
  refine semisimple_range u.T D.disk _ (fun x => D.outside c x) (fun y => ?_) sem
  exact ⟨conjDisk r c (band r (outside_cuts p.length) y),rfl⟩

theorem Row.active_spec (sem : Semisimple (u.T.comp D.disk)) {i : (P).index} (hi : hit i) :
    Row.Active D M m hm φ γ x₀ hi (Row.active D M m hm φ γ x₀ hi) := by
  refine ⟨fun x => rfl,rfl,rfl,?_⟩
  have last : cut C T m i m ≤ p.length-1 := by
    have h₁ := cut_lt C T m i hi.1 m (m+1) (by omega) le_rfl
    rw [cut_last,hit_length m hi] at h₁
    omega
  have h₀ := semisimple_at D M m sem hm (word_cuts C T hi.1 (hit_length m hi)) last
    (anchorOf (C := C) (T := T) (p := p) m hi).braid
  let c := anchorOf (C := C) (T := T) (p := p) m hi
  refine h₀.transport c.fiber.dualMap fun g x => ?_
  have e := conjRep_flat c.fiber.dualMap
    (u.T.comp (((D.at c.braid).comp (wordBand m hi)).comp φ.toMonoidHom)) (φ.symm g) x
  have k : φ (φ.symm g) = g := φ.apply_symm_apply g
  change c.fiber.dualMap (u.T (D.at c.braid (wordBand m hi (φ (φ.symm g)))) x) = _ at e
  rw [k] at e
  exact e

theorem rowAt_spec (sem : Semisimple (u.T.comp D.disk)) {i : (P).index} (hi : hit i) :
    Row.Active D M m hm φ γ x₀ hi (rowAt D M m hm φ γ x₀ i) := by
  rw [show rowAt D M m hm φ γ x₀ i = Row.active D M m hm φ γ x₀ hi from dite_eq_left hi]
  exact Row.active_spec D M m hm φ γ x₀ sem hi

/-- §4.2. All the restrictions to the spheres carrying the word. -/
def wordRows (sem : Semisimple (u.T.comp D.disk)) : TrackRows law m H X where
  b i := (rowAt D M m hm φ γ x₀ i).b
  L i := (rowAt D M m hm φ γ x₀ i).L
  anchor i hi := anchorOf m hi
  identify i hi := (rowAt_spec D M m hm φ γ x₀ sem hi).fiber
  inactive i hi := by
    rw [rowAt_idle D M m hm φ γ x₀ hi]
    exact ⟨rfl,rfl,rfl⟩
  cylinder := by
    intro i j hi hj v hv g hg x
    obtain ⟨e,hb⟩ := track_blocks C T m i j p.length v hv (hit_length m hi)
    rw [(rowAt_spec D M m hm φ γ x₀ sem hi).loop,(rowAt_spec D M m hm φ γ x₀ sem hj).loop]
    refine D.cylinder ((wordBand m hj).comp φ.toMonoidHom) (wordBand m hi) φ.toMonoidHom
      (fun d x => ?_) g hg x
    have h₁ := DFunLike.congr_fun (Blockwise.band (r := r)
      (Blockwise.mono hb) (word_cuts C T hi.1 (hit_length m hi))) (φ x)
    have h₂ := DFunLike.congr_fun (band_congr (r := r) (word_cuts C T hi.1 (hit_length m hi))
      (word_cuts C T hj.1 (hit_length m hj)) fun k _ => e k) (φ x)
    exact congrArg (D.at d) (h₁.trans h₂)
  natural := by
    intro i j hi hj
    have := fiber_finite (C := C) (T := T) (p := p) m hi
    have := fiber_finite (C := C) (T := T) (p := p) m hj
    have Ai := rowAt_spec D M m hm φ γ x₀ sem hi
    have Aj := rowAt_spec D M m hm φ γ x₀ sem hj
    rw [Ai.form,Aj.form]
    exact h.lift_natural (M.str m hm) φ.symm.toMonoidHom γ x₀ _ _ Aj.semi Ai.semi

end Row
end LeanK6.PeriodMaps.Family
end
