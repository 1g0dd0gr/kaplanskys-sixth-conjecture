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

public import LeanK6.Rigidity.FramedBraids.Lifts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
open LeanK6.ColoredSpheres.Braid
open Atlas Atlas.Punctures Geo Geo.PointCollisions Geo.Latitude Geo.Latitude.Ramification
open LocalSystems.Arithmetic.Curve
open scoped unitInterval
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

variable {α : Type*} (p : List α)

def closeBare (s : young p.get)
    (a : Path (Geo.origin p.length) (permute s.val (Geo.origin p.length))) :
    Path (Geo.base p) (Geo.base p) :=
  (a.map (ccont p)).cast rfl ((Geo.action (young p.get)).move_eq s (Geo.origin p.length)).symm

theorem braid_track_path (s : young p.get)
    (a : Path (Geo.origin p.length) (permute s.val (Geo.origin p.length))) :
    (deck p).track (startPoint p.length) (braid p (artin p (PathClasses.loop (closeBare p s a)))) = s := by
  change (deck p).track (startPoint p.length)
      (push (constantFrames_cont p) (Geo.base p)
        ((artin p).symm (artin p (PathClasses.loop (closeBare p s a))))) = s
  rw [MulEquiv.symm_apply_apply,push_loop]
  let q : Path (startPoint p.length) ((deck p).move s (startPoint p.length)) :=
    a.prod (Path.refl (Torus.base (Fin p.length)))
  exact ((deck p).track_iff _ _ _).mpr ⟨q,fun _ => rfl⟩

theorem braid_wind (g : Γ p) :
    ∃ (b : DiskBraids.colored p) (z : Torus.Wind (Fin p.length)), g = braid p b * wind p z := by
  obtain ⟨v,rfl⟩ := PathClasses.onto g
  let s := (deck p).endpoint (startPoint p.length) v
  obtain ⟨u,hu⟩ := (deck p).ends_endpoint (startPoint p.length) v
  let a : Path (Geo.origin p.length) (permute s.val (Geo.origin p.length)) :=
    u.map continuous_fst
  let b₀ := artin p (PathClasses.loop (closeBare p s a))
  let g := PathClasses.loop v
  let t := (braid p b₀)⁻¹ * g
  have btrack : (deck p).track (startPoint p.length) (braid p b₀) = s :=
    braid_track_path p s a
  have gtrack : (deck p).track (startPoint p.length) g = s := rfl
  have tk : t ∈ ((deck p).track (startPoint p.length)).ker := by
    rw [MonoidHom.mem_ker]
    change (deck p).track (startPoint p.length) ((braid p b₀)⁻¹ * g) = 1
    rw [map_mul,map_inv,btrack,gtrack,inv_mul_cancel]
  rw [(deck p).track_kernel] at tk
  obtain ⟨y,hy⟩ := tk
  obtain ⟨⟨k,l⟩,hk⟩ := (PathClasses.prod (Geo.origin p.length) (Torus.base (Fin p.length))).surjective y
  let z := (Torus.group (Fin p.length)).symm l
  refine ⟨b₀ * artin p (push (ccont p) (Geo.origin p.length) k), z,?_⟩
  have ht : upstairs p (k,l) = t := by
    change push (deck p).cont (startPoint p.length)
      (PathClasses.prod (Geo.origin p.length) (Torus.base (Fin p.length)) (k,l)) = t
    rw [hk,hy]
  have e : upstairs p (k,l) = upstairs p (k,1) * wind p z := by
    change upstairs p (k,l) = upstairs p (k,1) *
      upstairs p (1, (Torus.group (Fin p.length)) ((Torus.group (Fin p.length)).symm l))
    rw [MulEquiv.apply_symm_apply, ← map_mul]
    simp
  rw [upstairs_braid] at e
  rw [map_mul,mul_assoc,←e,ht]
  change g = braid p b₀ * ((braid p b₀)⁻¹ * g)
  simp

section Paths
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x x' : X} {y y' : Y}

theorem rectangle (a : Path x x') (b : Path y y') :
    (((Path.refl x).prod b).trans (a.prod (Path.refl y'))).Homotopic
      ((a.prod (Path.refl y)).trans ((Path.refl x').prod b)) := by
  rw [Path.trans_prod_eq_prod_trans (Path.refl x) a b (Path.refl y'),
    Path.trans_prod_eq_prod_trans a (Path.refl x') (Path.refl y) b]
  exact ⟨(Path.Homotopic.prodHomotopy (Path.Homotopy.reflTrans a) (Path.Homotopy.transRefl b)).trans
    (Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl a) (Path.Homotopy.reflTrans b)).symm⟩

theorem cast_hom {p q : Path x x'} {u v : X} (e : u=x) (f : v=x')
    (h : p.Homotopic q) : (p.cast e f).Homotopic (q.cast e f) := by
  subst u
  subst v
  exact h
end Paths

def closeFrame (s : young p.get) (v : Path (startPoint p.length) ((deck p).move s (startPoint p.length))) :
    Path (basepoint p) (basepoint p) :=
  (v.map (deck p).cont).cast rfl ((deck p).move_eq s (startPoint p.length)).symm

theorem closeFrame_hom (s : young p.get)
    {v w : Path (startPoint p.length) ((deck p).move s (startPoint p.length))}
    (h : v.Homotopic w) : (closeFrame p s v).Homotopic (closeFrame p s w) := by
  obtain ⟨h⟩ := h
  exact cast_hom _ _ ⟨h.map ⟨projectFramed p,(deck p).cont⟩⟩

theorem braid_wind_move (b : DiskBraids.colored p) (z : Torus.Wind (Fin p.length)) :
    let s := (deck p).track (startPoint p.length) (braid p b)
    braid p b * wind p z = wind p (z ∘ s.val.symm) * braid p b := by
  classical
  dsimp only
  obtain ⟨γ,hγ⟩ := PathClasses.onto ((artin p).symm b)
  let s := (Geo.action (young p.get)).endpoint (Geo.origin p.length) γ
  obtain ⟨a,ha⟩ := (Geo.action (young p.get)).ends_endpoint (Geo.origin p.length) γ
  have ga : closeBare p s a = γ := Path.ext (funext ha)
  have gb : artin p (PathClasses.loop (closeBare p s a)) = b := by
    rw [ga,hγ,MulEquiv.apply_symm_apply]
  have track : (deck p).track (startPoint p.length) (braid p b) = s := by
    rw [← braid_track_path p s a,gb]
  rw [track]
  choose v hv using (fun i : Fin p.length => PathClasses.onto (degree.symm (z i)))
  let t : Path (Torus.base (Fin p.length)) (Torus.base (Fin p.length)) :=
    Path.pi (as:=Torus.base _) (bs:=Torus.base _) v
  let t' : Path (Torus.base (Fin p.length)) (Torus.base (Fin p.length)) :=
    Path.pi (as:=Torus.base _) (bs:=Torus.base _) (fun i => v (s.val.symm i))
  have tLoop : PathClasses.loop t = Torus.group _ z := by
    dsimp only [t]
    rw [← PathClasses.pi_loop]
    simp only [hv,Torus.group,MulEquiv.trans_apply]
    rfl
  have t'Loop : PathClasses.loop t' = Torus.group _ (z ∘ s.val.symm) := by
    dsimp only [t']
    rw [← PathClasses.pi_loop]
    simp only [hv,Torus.group,MulEquiv.trans_apply]
    rfl
  let a₀ := a.prod (Path.refl (Torus.base (Fin p.length)))
  let u₀ := (Path.refl (Geo.origin p.length)).prod t
  let u₁ := (Path.refl (permute s.val (Geo.origin p.length))).prod t
  let vp := t.map (fiber_cont p)
  let vp' := t'.map (fiber_cont p)
  let ap := (closeBare p s a).map (constantFrames_cont p)
  have eb : PathClasses.loop ap = braid p b := by
    change PathClasses.loop ap = push (constantFrames_cont p) (Geo.base p) ((artin p).symm b)
    rw [←hγ,←ga,push_loop]
  have ez : PathClasses.loop vp = wind p z := by
    dsimp only [vp]
    rw [←push_loop,tLoop,fiber_wind]
  have ez' : PathClasses.loop vp' = wind p (z ∘ s.val.symm) := by
    dsimp only [vp']
    rw [←push_loop,t'Loop,fiber_wind]
  have l : closeFrame p s (u₀.trans a₀) = vp.trans ap := by
    apply Path.ext
    funext x
    simp only [closeFrame,a₀,u₀,vp,ap,Path.cast_coe,Path.map_coe,Function.comp_apply,Path.trans_apply]
    split <;> rfl
  have r : closeFrame p s (a₀.trans u₁) = ap.trans vp' := by
    apply Path.ext
    funext x
    simp only [closeFrame,a₀,u₁,ap,vp',Path.cast_coe,Path.map_coe,Function.comp_apply,Path.trans_apply]
    split
    · rfl
    · rename_i hx
      change projectFramed p (permute s.val (Geo.origin p.length), t _) =
        projectFramed p (Geo.origin p.length,t' _)
      symm
      apply (orbitEq p _ _).mpr
      refine ⟨s,Prod.ext rfl ?_⟩
      funext i
      change v (s.val.symm (s.val i)) _ = v i _
      rw [Equiv.symm_apply_apply]
  have h : (closeFrame p s (u₀.trans a₀)).Homotopic (closeFrame p s (a₀.trans u₁)) :=
    closeFrame_hom p s (rectangle a t)
  rw [l,r] at h
  have hh := loop_eq.mpr h
  rw [PathClasses.trans,PathClasses.trans,eb,ez,ez'] at hh
  exact hh

end LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
