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

public import LeanK6.Rigidity.Cohomology.Sphere.SheetPadding
public import LeanK6.Rigidity.FramedBraids.Split

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion

open LeanK6.ColoredSpheres.Braid DiskBraids Atlas Atlas.Punctures Geo.Latitude

namespace Matched

def phase (z : Multiplicative ℤ) : Path one.upper one.upper :=
  if z = 1 then Path.refl _ else (PathClasses.onto (degree.symm z)).choose

theorem phase_one : phase 1 = Path.refl one.upper := ite_eq_left rfl

theorem phase_loop (z : Multiplicative ℤ) : PathClasses.loop (phase z) = degree.symm z := by
  by_cases hz : z = 1
  · rw [hz,phase_one,PathClasses.refl,map_one]
  exact (congrArg PathClasses.loop (ite_eq_right hz)).trans (PathClasses.onto _).choose_spec

def framePath {m : ℕ} (z : Torus.Wind (Fin m)) : Path (Torus.base (Fin m)) (Torus.base (Fin m)) :=
  Path.pi (as:=Torus.base _) (bs:=Torus.base _) (fun i => phase (z i))

theorem frameLoop {m : ℕ} (z : Torus.Wind (Fin m)) :
    PathClasses.loop (framePath z) = Torus.group _ z := by
  rw [framePath,← PathClasses.pi_loop]
  simp only [phase_loop,Torus.group,MulEquiv.trans_apply]
  rfl

variable {α : Type*} {p q : List α}

theorem preserves_colors {g : Perm p.length} {a : Bare.Route g}
    {x : DiskBraids.colored p} (hx : Bare.artin a = x.val) : g ∈ young p.get := by
  have hc : x.val ∈ (young p.get).comap (positions p.length) :=
    (congrArg (fun G => x.val ∈ G) (colors p)).mp x.property
  rw [← Bare.artin_ends a,hx]
  exact hc

def bundle {g : young p.get} (a : Bare.Route g.val) (z : Torus.Wind (Fin p.length)) :
    DiskPath p g := a.prod (framePath z)

theorem close_bare {g : young p.get} {a : Bare.Route g.val}
    {x : DiskBraids.colored p} (hx : Bare.artin a = x.val) :
    Geo.artin p (PathClasses.loop (closeBare p g a)) = x := by
  apply Subtype.ext
  rw [Geo.artin_erase,← hx,Bare.artin,Bare.forget,close_mk]
  rfl

theorem disk_bundle {g : young p.get} {a : Bare.Route g.val}
    {x : DiskBraids.colored p} (hx : Bare.artin a = x.val) (z : Torus.Wind (Fin p.length)) :
    disk p (bundle (g := g) a z) = braid p x * wind p z := by
  let t := framePath z
  let u := (Path.refl (Geo.origin p.length)).prod t
  let v := a.prod (Path.refl (Torus.base (Fin p.length)))
  let r := t.map (fiber_cont p)
  let s := (closeBare p g a).map (constantFrames_cont p)
  have hu : PathClasses.loop r = wind p z := by
    rw [show r = (framePath z).map (fiber_cont p) from rfl,
      ← push_loop,frameLoop,fiber_wind]
  have hv : PathClasses.loop s = braid p x := by
    change PathClasses.loop s = push (constantFrames_cont p) (Geo.base p) ((Geo.artin p).symm x)
    rw [← close_bare (g := g) hx,MulEquiv.symm_apply_apply,push_loop]
  have he : closeFrame p g (u.trans v) = r.trans s := by
    apply Path.ext
    funext w
    simp only [closeFrame,u,v,r,s,Path.cast_coe,Path.map_coe,Function.comp_apply,Path.trans_apply]
    split <;> rfl
  have hom : (u.trans v).Homotopic (bundle (g := g) a z) := by
    unfold u v
    rw [Path.trans_prod_eq_prod_trans]
    exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.reflTrans a) (Path.Homotopy.transRefl t)⟩
  obtain ⟨k⟩ := closeFrame_hom p g hom
  rw [disk,close_mk]
  exact (PathClasses.hom k).symm.trans (by rw [he,PathClasses.trans,hv,hu])

def Extended (e : p.length ≤ q.length) (x : FramedLifts.Γ p) (y : FramedLifts.Γ q) : Prop :=
  ∃ (b : colored p) (c : colored q) (z : Torus.Wind (Fin p.length)) (w : Torus.Wind (Fin q.length)),
    x = braid p b * wind p z ∧ y = braid q c * wind q w ∧
    pad e b.val = c.val ∧ (∀ i, w (Fin.castLE e i) = z i) ∧ (∀ j, p.length ≤ j.val → w j = 1)

structure Pair (e : p.length ≤ q.length) {g : young p.get} {h : young q.get}
    (a : DiskPath p g) (b : DiskPath q h) : Prop where
  bounded : ∀ t i, (center (a t) i).re + 1 ≤ (p.length : ℝ)
  first : ∀ t i, center (b t) (Fin.castLE e i) = center (a t) i
  first_frame : ∀ t i, tangent (b t) (Fin.castLE e i) = tangent (a t) i
  last : ∀ t i, p.length ≤ i.val → center (b t) i = center (Special.affineSource q) i
  last_frame : ∀ t i, p.length ≤ i.val → tangent (b t) i = tangent (Special.affineSource q) i

theorem paths {e : p.length ≤ q.length} {x : FramedLifts.Γ p} {y : FramedLifts.Γ q}
    (H : Extended e x y) :
    ∃ (g : young p.get) (h : young q.get) (a : DiskPath p g) (b : DiskPath q h),
      disk p a = x ∧ disk q b = y ∧ Pair e a b := by
  obtain ⟨u,v,z,w,rfl,rfl,hpad,hw,hw'⟩ := H
  obtain ⟨g,h,a,b,ha,hb,hd,H⟩ := Bare.paired e u.val
  rw [hpad] at hb
  let s : young p.get := ⟨g,preserves_colors (p := p) (g := g) (a := a) (x := u) ha⟩
  let t : young q.get := ⟨h,preserves_colors (p := q) (g := h) (a := b) (x := v) hb⟩
  refine ⟨s,t,bundle (p := p) (g := s) a z,bundle (p := q) (g := t) b w,
    disk_bundle (p := p) (g := s) (a := a) (x := u) ha z,
    disk_bundle (p := q) (g := t) (a := b) (x := v) hb w,
    hd,H.keep,?_,H.fixed,?_⟩
  · intro r i
    change (phase (w (Fin.castLE e i)) r).val = (phase (z i) r).val
    rw [hw]
  intro r i hi
  change (phase (w i) r).val = one.upper.val
  rw [hw' i hi,phase_one]
  rfl

end Matched

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
