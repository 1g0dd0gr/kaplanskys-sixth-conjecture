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

public import LeanK6.Rigidity.Cohomology.Sphere.BoundarySeen
public import LeanK6.Rigidity.Cohomology.Sphere.GaugeDecompose
public import LeanK6.Rigidity.Cohomology.Sphere.RightTurn
public import LeanK6.Rigidity.Cohomology.Sphere.Central
public import LeanK6.Rigidity.Cohomology.Sphere.Representation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open LocalSystems.Arithmetic.Ordered.Cluster
set_option maxHeartbeats 900000

theorem prefix_commute_positive {m : ℕ} (hm : 0 < m)
    (σ : Perm m) (fix : σ ⟨m-1, by omega⟩ = ⟨m-1, by omega⟩) :
    Commute (twist m 0 (m-1)) (positive σ) := by
  let q : Fin m := ⟨m-1, by omega⟩
  change σ q = q at fix
  induction H : (inversions σ).card using Nat.strong_induction_on generalizing σ with
  | ind n ih =>
    subst n
    by_cases d : ∃ a, desc σ a
    · obtain ⟨a, ha⟩ := d
      have e : a.i + 1 < m-1 := by
        have z := a.bound
        by_contra! hn
        have hr : a.r = q := Fin.ext (by change a.i+1=m-1; omega)
        change σ a.r < σ a.l at ha
        rw [hr,fix] at ha
        have b := (σ a.l).isLt
        change m-1 < (σ a.l).val at ha
        omega
      have hs : a.s q = q := by
        rw [Edge.s,Equiv.swap_apply_def]
        have l : q ≠ a.l := by intro k; have := congrArg Fin.val k; change m-1=a.i at this; omega
        have r : q ≠ a.r := by intro k; have := congrArg Fin.val k; change m-1=a.i+1 at this; omega
        simp [l,r]
      rw [positive.rule _ a ha]
      exact (ih _ (drop σ a ha) (σ*a.s) (by change σ (a.s q) = q; rw [hs,fix]) rfl).mul_right
        (commute_twist_gen (by omega) (by omega) (by omega))
    · rw [no_desc _ d,positive.one]
      exact Commute.one_right _

theorem prefix_conjugate_pure {α : Type*} (p : List α) (hm : 0 < p.length) (a b : Disk p.length)
    (eq : positions p.length a ⟨p.length-1,by omega⟩ = positions p.length b ⟨p.length-1,by omega⟩) :
    ∃ g : colored p, positions p.length g.val = 1 ∧
      a * twist p.length 0 (p.length-1) * a⁻¹ = g.val * (b * twist p.length 0 (p.length-1) * b⁻¹) * g.val⁻¹ := by
  let m := p.length
  let σ := (positions m b)⁻¹ * positions m a
  let j : Fin m := ⟨m-1,by omega⟩
  have hx : σ j = j := by
    change (positions m b).symm (positions m a j) = j
    rw [show positions m a j = positions m b j from eq, Equiv.symm_apply_apply]
  let c := positive σ
  have hc : Commute (twist m 0 (m-1)) c := prefix_commute_positive hm σ hx
  let g := a * c⁻¹ * b⁻¹
  have pg : positions m g = 1 := by
    simp only [g, c, map_mul, map_inv, positions_positive, σ, mul_inv_rev]
    group
  have hg : g ∈ colored p := by
    rw [colors]
    change positions p.length g ∈ young p.get
    rw [pg]
    exact Subgroup.one_mem _
  refine ⟨⟨g,hg⟩,pg,?_⟩
  change a * _ * a⁻¹ = g * (b * _ * b⁻¹) * g⁻¹
  have ag : a = g*b*c := by dsimp [g]; group
  rw [ag]
  calc
    g * b * c * twist m 0 (m-1) * (g*b*c)⁻¹ =
      g*b * twist m 0 (m-1) * c * (g*b*c)⁻¹ := by
        rw [mul_assoc (g*b), hc.symm.eq, ← mul_assoc]
    _ = _ := by change _ = g * (b * twist m 0 (m-1) * b⁻¹) * g⁻¹; group

open Atlas Atlas.Punctures Geo.Latitude ColoredDisk ColoredDisk.FramedLifts PointCollisions Rotate LocalSystems.Arithmetic.Curve
open Filter
open scoped unitInterval Topology
variable {α : Type*} (p : List α)

theorem route_labels (x : LocalSystems.Tests p) :
    (route p x).labels = positions p.length x.1.out := by
  let f := (route p x).labels
  have hx := PointCollisions.right (m := p.length) (l := leftEnd p x) (t := width p x)
    Arc.scale.a Arc.scale.pos
  let r := (Sheet.start hx).map (permute f).continuous
  let a := (route p x).path.trans r.symm
  have er : readOrdered r = 1 := by
    rw [readOrdered_permute]
    apply PointCollisions.clear_path
    intro t
    exact ⟨_, Sheet.lerp_mem (Sheet.origin_mem _) hx t, rfl⟩
  have ea := readOrdered_positions a
  rw [show readOrdered a = x.1.out⁻¹ by
    rw [show a = (route p x).path.trans r.symm from rfl,
      readOrdered_trans,readOrdered_symm,er,inv_one,mul_one]
    exact (route p x).read, map_inv] at ea
  exact (inv_injective ea).symm

theorem wind_commute_pure (g : colored p) (pure : positions p.length g.val = 1)
    (z : Torus.Wind (Fin p.length)) : Commute (braid p g) (wind p z) := by
  obtain ⟨γ,hγ⟩ := PathClasses.onto ((artin p).symm g)
  let t := (Geo.action (young p.get)).endpoint (Geo.origin p.length) γ
  obtain ⟨b,hb⟩ := (Geo.action (young p.get)).ends_endpoint (Geo.origin p.length) γ
  have eq : closeBare p t b = γ := Path.ext (funext hb)
  have read : artin p (PathClasses.loop γ) = g := by
    rw [hγ,MulEquiv.apply_symm_apply]
  have tr := braid_track_path p t b
  rw [eq,read] at tr
  have t1 : t.val = 1 := by
    change ((Geo.action (young p.get)).track (Geo.origin p.length) (PathClasses.loop γ)).val = 1
    rw [← artin_track,read,pure]
  have h := braid_wind_move p g z
  dsimp only at h
  rw [tr] at h
  change braid p g * wind p z = wind p (z ∘ t.val.symm) * braid p g at h
  rw [t1] at h
  exact h

open LeanK6.PeriodMaps.Puncture.Forget
open ColoredDisk.FramedLifts

theorem nodeLift_empty (x : LocalSystems.Tests p) (hx : width p x = 0) :
    nodeLift p x = 1 := by
  have n : LocalSystems.node p x = 1 := by
    apply Subtype.ext
    change x.1.out⁻¹ * twist p.length (leftEnd p x) (width p x) * x.1.out = 1
    simp [hx,twist]
  have w : winding p x = 1 := by
    funext i
    have hn : ¬ PointCollisions.inside (leftEnd p x) (width p x) ((route p x).labels i) := by
      rintro ⟨a,b⟩
      omega
    exact ite_eq_right hn
  simp [nodeLift,corrected,n,w]

theorem nodeLift_single (x : LocalSystems.Tests p) (hx : width p x = 1) :
    ∃ i : Fin p.length, nodeLift p x = (mark p i)⁻¹ := by
  have l : leftEnd p x + width p x ≤ p.length := x.2.property
  let k : Fin p.length := ⟨leftEnd p x,by omega⟩
  let i := (route p x).labels.symm k
  have n : LocalSystems.node p x = 1 := by
    apply Subtype.ext
    change x.1.out⁻¹ * twist p.length (leftEnd p x) (width p x) * x.1.out = 1
    simp [hx,twist,DiskBraids.under,DiskBraids.over]
  have w : winding p x = Torus.axis i := by
    funext j
    have hn : PointCollisions.inside (leftEnd p x) (width p x) ((route p x).labels j) ↔ j = i := by
      have e : PointCollisions.inside (leftEnd p x) (width p x) ((route p x).labels j) ↔
          (route p x).labels j = k := by
        change (_ ≤ _ ∧ _ < _) ↔ _
        rw [Fin.ext_iff]
        change (_ ≤ _ ∧ _ < _) ↔ (_ = leftEnd p x)
        omega
      rw [e]
      exact Iff.symm (Equiv.eq_symm_apply (route p x).labels)
    by_cases e : j = i
    · subst j; simp [winding, hn, Torus.axis]
    · simp [winding, hn, Torus.axis, e]
  exact ⟨i,by simp [nodeLift,corrected,n,w,FramedLifts.mark]⟩

theorem gaugeToFramed_killed (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)) (a) :
    framedSpherePush p h y (gaugeToFramed p h a) = 1 :=
  (framedSpherePush_kernel_gauge p h y _).mpr ⟨a,rfl⟩

theorem nodeLift_full (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (x : LocalSystems.Tests p) (hx : width p x = p.length) :
    framedSpherePush p h y (nodeLift p x) = 1 := by
  have l : leftEnd p x + width p x ≤ p.length := x.2.property
  have l0 : leftEnd p x = 0 := by omega
  have n : LocalSystems.node p x = LeanK6.ColoredSpheres.Braid.DiskBraids.full p := by
    apply Subtype.ext
    change x.1.out⁻¹ * twist p.length (leftEnd p x) (width p x) * x.1.out = _
    rw [l0,hx,mul_assoc,(full_central x.1.out).eq,←mul_assoc,inv_mul_cancel,one_mul]
    rfl
  obtain ⟨b,z,de,bv,ze⟩ := gaugeToFramed_rigid_decomp p h
  have b' : b = (LeanK6.ColoredSpheres.Braid.DiskBraids.full p)⁻¹ := Subtype.ext bv
  have z' : z = winding p x := by
    funext i
    have hn : PointCollisions.inside (leftEnd p x) (width p x) ((route p x).labels i) := by
      rw [l0,hx]
      exact ⟨Nat.zero_le _,by simpa using! ((route p x).labels i).isLt⟩
    apply Multiplicative.toAdd.injective
    rw [ze,winding,ite_eq_left hn]
    rfl
  have eq := gaugeToFramed_killed p h y (PathClasses.loop
    (rigidGaugeLoop _ (atStartGauge (p.length-3))))
  rw [de,b',z',map_mul,map_inv,map_inv,inv_mul_eq_one] at eq
  rw [nodeLift,corrected,n,map_mul,map_inv,eq,mul_inv_cancel]


theorem forget_ordered_loop (u : Path (startPoint p.length) (startPoint p.length)) :
    (FramedLifts.forget p (PathClasses.loop (u.map (deck p).cont))).val =
      (readOrdered (u.map continuous_fst))⁻¹ := by
  change (artin p (push (bare_cont p) (basepoint p) (PathClasses.loop _))).val = _
  rw [push_loop]
  change Sheet.read p.length (PathClasses.loop _) = _
  rw [Sheet.read,Charts.holonomy_loop]
  rfl

theorem relabel_pole_data (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (u : Path (startPoint p.length) (startPoint p.length))
    (hu : ∀ t, (byLength p.length h).normalize (u t) = (byLength p.length h).normalize (startPoint p.length))
    (s : Perm p.length) :
    ∃ (b : colored p) (z : Torus.Wind (Fin p.length)) (a : Disk p.length),
      positions p.length a = s⁻¹ ∧ framedSpherePush p h y (braid p b * wind p z) = 1 ∧
      b.val = a * (FramedLifts.forget p (PathClasses.loop (u.map (deck p).cont))).val * a⁻¹ ∧
      ∀ i, z i = degree (PathClasses.loop (u.map ((continuous_apply (s i)).comp continuous_snd))) := by
  obtain ⟨r⟩ := PathConnectedSpace.joined (Geo.origin p.length) (permute s (Geo.origin p.length))
  let f := Path.refl (Torus.base (Fin p.length))
  let R : Path (startPoint p.length) (FramedLifts.relabel s (startPoint p.length)) := r.prod f
  let U := u.map (FramedLifts.relabel s).continuous
  let v := (R.trans U).trans R.symm
  obtain ⟨b,z,hz,hb,hw⟩ := framed_parts_of_ordered p v
  refine ⟨b,z,readOrdered r,readOrdered_positions r,?_,?_,?_⟩
  · rw [←hz,affineArcMap_loop p h y,Path.map_trans,Path.map_trans,←Path.map_symm]
    have hloop : PathClasses.loop (U.map (affineArcMap p h y).continuous) = 1 := by
      have e : U.map (affineArcMap p h y).continuous = Path.refl _ := by
        apply Path.ext
        funext t
        change (affineArcMap p h y) (FramedLifts.relabel s (u t)) = _
        unfold affineArcMap
        simp only [Path.refl_apply,ContinuousMap.coe_mk, (byLength p.length h).equivariant,hu]
      rw [e,PathClasses.refl]
    change PointCollisions.around (R.map (affineArcMap p h y).continuous)
      (U.map (affineArcMap p h y).continuous) = 1
    rw [←back_loop,hloop,map_one]
  · rw [hb,forget_ordered_loop,forget_ordered_loop]
    have eq : v.map continuous_fst =
      (r.trans ((u.map continuous_fst).map (permute s).continuous)).trans r.symm := by
      rw [Path.map_trans,Path.map_trans,←Path.map_symm]
      rfl
    rw [eq,readOrdered_trans,readOrdered_trans,readOrdered_symm,readOrdered_permute]
    group
  · intro i
    rw [hw]
    let Q := (continuous_apply i).comp (continuous_snd : Continuous (Prod.snd :
      Ordered p.length → Frames p.length))
    rw [show v = (R.trans U).trans R.symm from rfl,Path.map_trans,Path.map_trans,←Path.map_symm]
    have a : R.map Q = Path.refl one.upper := by ext t; rfl
    change degree (PointCollisions.around (R.map Q) (U.map Q)) = _
    rw [a,around_refl]
    rfl

theorem pole_relation_all_marks (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (k : Fin p.length) :
    ∃ (b : colored p) (z : Torus.Wind (Fin p.length)) (g : Disk p.length),
      framedSpherePush p h y (braid p b * wind p z) = 1 ∧
      positions p.length g ⟨p.length-1,by omega⟩ = k ∧
      b.val = g * (twist p.length 0 (p.length-1))⁻¹ * g⁻¹ * twist p.length 0 p.length ∧
      ∀ j, (z j).toAdd = if j = k then -2 else 0 := by
  let N := p.length-3
  obtain ⟨stem⟩ := access_pole N
  obtain ⟨r,pos,far⟩ := chosenRadii N
  let i : Fin (N+2) := 0
  let near : ∀ (j l : Fin (N+2)), l ≠ j → r j < |RealCuts.startMark N l-RealCuts.startMark N j| :=
    fun j l e => (show r j < 2*r j by linarith [pos j]).trans (far j l e)
  let t := poleFactor (atStartGauge N) stem (poleGen N r pos near i)
  obtain ⟨b,z,g,k',de,gk,bv,zv⟩ := gaugeToFramed_pole_decomp p h stem r pos far i
  have de' : gaugeToFramed p h t = braid p b * wind p z := de
  have hk := gaugeToFramed_killed p h y t
  obtain ⟨u,ueq,hu⟩ := (framedSpherePush_kernel p h y _).mp hk
  let s := Equiv.swap k' k
  obtain ⟨B,Z,a,pa,kill,bb,zz⟩ := relabel_pole_data p h y u hu s
  have U : PathClasses.loop (u.map (deck p).cont) = braid p b * wind p z := ueq.trans de'
  have F : FramedLifts.forget p (PathClasses.loop (u.map (deck p).cont)) = b := by
    rw [U,map_mul,forget_braid,forget_wind,mul_one]
  obtain ⟨b₀,z₀,e₀,B₀,Z₀⟩ := framed_parts_of_ordered p u
  have z0 : z₀ = z := ((braid_wind_injective p) (e₀.symm.trans U) :
    (b₀,z₀) = (b,z)) |> congrArg Prod.snd
  have eq : ∀ j, Z j = z (s j) := by
    intro j
    rw [zz,← z0,Z₀]
  refine ⟨B,Z,a*g,kill,?_,?_,?_⟩
  · rw [map_mul,Equiv.Perm.mul_apply,gk,pa]
    simp [s]
  · rw [bb,F,bv]
    let f := twist p.length 0 p.length
    let t := twist p.length 0 (p.length-1)
    change a * (g*t⁻¹*g⁻¹*f) * a⁻¹ = (a*g)*t⁻¹*(a*g)⁻¹*f
    calc
      _ = (a*g*t⁻¹*g⁻¹) * (f*a⁻¹) := by group
      _ = _ := by
        have hf : Commute f a⁻¹ := full_central a⁻¹
        rw [hf.eq]
        group
  · intro j
    rw [eq,zv]
    have c : s j = k' ↔ j = k := by
      rw [← Equiv.eq_symm_apply]
      simp [s]
    simp [c]


def fullWind (p : List α) : Torus.Wind (Fin p.length) := fun _ => Multiplicative.ofAdd 1

theorem full_braid_eq_wind (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)) :
    framedSpherePush p h y (braid p (LeanK6.ColoredSpheres.Braid.DiskBraids.full p)) =
      framedSpherePush p h y (wind p (fullWind p)) := by
  obtain ⟨b,z,de,bv,ze⟩ := gaugeToFramed_rigid_decomp p h
  have b' : b = (LeanK6.ColoredSpheres.Braid.DiskBraids.full p)⁻¹ := Subtype.ext bv
  have z' : z = fullWind p := by
    funext j
    exact Multiplicative.toAdd.injective (ze j)
  have eq := gaugeToFramed_killed p h y (PathClasses.loop
    (rigidGaugeLoop _ (atStartGauge (p.length-3))))
  rw [de,b',z',map_mul,map_inv,map_inv,inv_mul_eq_one] at eq
  exact eq

theorem node_omitted_prefix (x : LocalSystems.Tests p) (h : 3 ≤ p.length)
    (hx : width p x = p.length-1) :
    ∃ (g : Disk p.length) (k : Fin p.length),
    (LocalSystems.node p x).val = g * twist p.length 0 (p.length-1) * g⁻¹ ∧
    positions p.length g ⟨p.length-1,by omega⟩ = k ∧
    winding p x = fullWind p / Torus.axis k := by
  let t := p.length-1
  let m := p.length
  let a := x.1.out
  let l := leftEnd p x
  have bd : l + t ≤ m := by simpa [l,t,m,hx] using! x.2.property
  let j0 : Fin m := ⟨t,by dsimp [m,t]; omega⟩
  let jmin : Fin m := ⟨0,by dsimp [m]; omega⟩
  let j : Fin m := if l = 0 then j0 else jmin
  let k := (positions m a).symm j
  have labels := route_labels p x
  have H (i : Fin m) : inside l t ((route p x).labels i) ↔ i ≠ k := by
    rw [labels,ne_eq,Equiv.eq_symm_apply]
    have E : l=0 ∨ l=1 := by dsimp [t,m] at bd; omega
    rcases E with E|E
    · change inside l t (positions m a i) ↔ (positions m a i) ≠ j
      simp only [j,E,ite_eq_left,inside,zero_le,zero_add,true_and,ne_eq,Fin.ext_iff]
      have := (positions m a i).isLt
      change _ < t ↔ ¬ _ = t
      dsimp [m,t] at *
      omega
    · change inside l t (positions m a i) ↔ (positions m a i) ≠ j
      simp only [j,E,one_ne_zero,ite_false,inside,ne_eq,Fin.ext_iff,jmin]
      have := (positions m a i).isLt
      change (1≤ _ ∧ _ < 1+t) ↔ ¬ _ = 0
      dsimp [m,t] at *
      omega
  have W : winding p x = fullWind p / Torus.axis k := by
    funext i
    change (if inside l (width p x) ((route p x).labels i) then _ else _) = _
    rw [hx]
    by_cases E : i=k
    · have hz : ¬ inside l t ((route p x).labels i) := fun h => (H i).mp h E
      rw [ite_eq_right hz]
      subst i
      simp [fullWind,Torus.axis]
    · have hz : inside l t ((route p x).labels i) := (H i).mpr E
      rw [ite_eq_left hz]
      simp [fullWind,Torus.axis,E]
  have E : l=0 ∨ l=1 := by dsimp [t,m] at bd; omega
  rcases E with E|E
  · refine ⟨a⁻¹,k,?_,?_,W⟩
    · change a⁻¹ * twist m l (width p x) * a = _
      rw [E,hx,inv_inv]
    · change positions m a⁻¹ j0 = _
      simp [k,j,E,Equiv.Perm.inv_def]
  · let u := (DiskBraids.over m 0 t)⁻¹
    have ut : 0+t<m := by dsimp [t,m]; omega
    have base : (positions m u) j0 = jmin := by
      apply Fin.ext
      change ((positions m ((DiskBraids.over m 0 t)⁻¹)) j0).val = 0
      rw [map_inv,← under_inv ut,under_num ut]
      simp [j0]
    have eq := right_twist (m:=m) (i:=t) (t:=t)
      (by dsimp [t,m]; omega) le_rfl
    have eq' : u * twist m 0 t * u⁻¹ = twist m 1 t := by simpa [u] using! eq
    refine ⟨a⁻¹*u,k,?_,?_,W⟩
    · change a⁻¹ * twist m l (width p x) * a = _
      rw [E,hx,←eq']
      change _ = (a⁻¹*u)*twist m 0 t*(a⁻¹*u)⁻¹
      group
    · change positions m (a⁻¹*u) j0 = _
      rw [map_mul, Equiv.Perm.mul_apply,base,map_inv]
      simp [k,j,E,Equiv.Perm.inv_def]


theorem nodeLift_omitted (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (x : LocalSystems.Tests p) (hx : width p x = p.length-1) :
    ∃ k : Fin p.length, framedSpherePush p h y (nodeLift p x) =
      (framedSpherePush p h y (FramedLifts.mark p k))⁻¹ := by
  obtain ⟨g,k,nv,gk,W⟩ := node_omitted_prefix p x h hx
  obtain ⟨b,z,a,kill,ak,bv,zv⟩ := pole_relation_all_marks p h y k
  let t := twist p.length 0 (p.length-1)
  let F := LeanK6.ColoredSpheres.Braid.DiskBraids.full p
  let c := F * b⁻¹
  have cv : c.val = a*t*a⁻¹ := by
    change twist p.length 0 p.length * b.val⁻¹ = _
    rw [bv]
    change twist p.length 0 p.length * (a*t⁻¹*a⁻¹*twist p.length 0 p.length)⁻¹ = _
    group
  obtain ⟨d,pd,rel⟩ := prefix_conjugate_pure p (by omega) g a (gk.trans ak.symm)
  have n : LocalSystems.node p x = d*c*d⁻¹ := by
    apply Subtype.ext
    change _ = d.val*c.val*d.val⁻¹
    rw [cv,nv]
    exact rel
  let S := framedSpherePush p h y
  have B : S (braid p b) = (S (wind p z))⁻¹ := by
    change S (braid p b * wind p z) = 1 at kill
    rw [map_mul,mul_eq_one_iff_eq_inv] at kill
    exact kill
  have C : S (braid p c) = S (wind p (fullWind p * z)) := by
    dsimp only [c,F]
    rw [map_mul,map_inv,map_mul,map_inv,full_braid_eq_wind,B,inv_inv,
      map_mul,map_mul]
  have P : S (braid p (LocalSystems.node p x)) = S (wind p (fullWind p*z)) := by
    rw [n,map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,C]
    have comm : Commute (S (braid p d)) (S (wind p (fullWind p*z))) :=
      (wind_commute_pure p d pd _).map S
    rw [comm.eq,mul_assoc,mul_inv_cancel,mul_one]
  have fin : fullWind p*z*(winding p x)⁻¹ = (Torus.axis k)⁻¹ := by
    funext i
    apply Multiplicative.toAdd.injective
    have e : (Torus.axis k i).toAdd = if i=k then 1 else 0 := by
      by_cases hi : i=k
      · subst i; simp [Torus.axis]
      · simp [Torus.axis,hi]
    rw [W]
    change 1 + (z i).toAdd - (1 - (Torus.axis k i).toAdd) = -(Torus.axis k i).toAdd
    rw [zv,e]
    split <;> omega
  refine ⟨k,?_⟩
  change S (nodeLift p x) = (S (FramedLifts.mark p k))⁻¹
  rw [nodeLift,corrected,map_mul,map_inv,P,←S.map_inv,←S.map_mul,
    ←(wind p).map_inv,←(wind p).map_mul,fin,(wind p).map_inv,S.map_inv]
  rfl


def stableTest (p : List α) : Set (Γ p) :=
  (nodeLift p '' {x : LocalSystems.Tests p | 2 ≤ width p x ∧ width p x + 2 ≤ p.length}) ∪
  Set.range (FramedLifts.mark p)

theorem seen_single_inv {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {j : C(X,Z)} {o : X} {g : FundamentalGroup X o}
    (h : LocalSystems.Edge.Seen j o {g}) : LocalSystems.Edge.Seen j o {g⁻¹} := by
  intro t ht
  obtain rfl : t = g⁻¹ := Set.mem_singleton_iff.mp ht
  obtain ⟨c,hc⟩ := h g (Set.mem_singleton _)
  refine ⟨c, fun O op mem => ?_⟩
  obtain ⟨d,hd,x,a,b,inside,e⟩ := hc O op mem
  refine ⟨d,hd,x,a,b.symm,fun t => inside (unitInterval.symm t),?_⟩
  change PointCollisions.around a b.symm = _
  rw [inv_pow,←e]
  change PointCollisions.around a b.symm = (PointCollisions.around a b)⁻¹
  calc
    PointCollisions.around a b.symm = PointCollisions.back a (PathClasses.loop b.symm) :=
      (PointCollisions.back_loop a b.symm).symm
    _ = (PointCollisions.back a (PathClasses.loop b))⁻¹ := by rw [PathClasses.symm,map_inv]
    _ = (PointCollisions.around a b)⁻¹ := congrArg Inv.inv (PointCollisions.back_loop a b)

theorem seen_stable_tests (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    {Z : Type*} [TopologicalSpace Z] (j : C(SphereSpace p h,Z))
    (assm : LocalSystems.Edge.Seen j (sphereBase p h y) (framedSpherePush p h y '' stableTest p)) :
    LocalSystems.Edge.Seen j (sphereBase p h y)
      (Group.conjugatesOfSet (framedSpherePush p h y '' tested p)) := by
  apply LocalSystems.Edge.Seen.conjugates
  let o := sphereBase p h y
  let S := framedSpherePush p h y
  have mk (i : Fin p.length) : LocalSystems.Edge.Seen j o {S (FramedLifts.mark p i)} := by
    intro g hg
    obtain rfl : g = S (FramedLifts.mark p i) := Set.mem_singleton_iff.mp hg
    exact assm _ ⟨_,Or.inr ⟨i,rfl⟩,rfl⟩
  have id : LocalSystems.Edge.Seen j o {1} := by
    intro g hg
    obtain rfl : g = 1 := Set.mem_singleton_iff.mp hg
    refine ⟨j o, fun O op mem => ⟨1,one_ne_zero,o,Path.refl o,Path.refl o,fun _ => mem,?_⟩⟩
    simp only [PathClasses.trans,PathClasses.symm,PathClasses.refl,one_mul,inv_one,one_pow]
  rintro _ ⟨_,hx,rfl⟩
  rcases hx with (⟨x,rfl⟩ | ⟨i,rfl⟩)
  · have bound : leftEnd p x + width p x ≤ p.length := x.2.property
    by_cases h0 : width p x = 0
    · rw [nodeLift_empty p x h0,map_one]
      exact id _ (Set.mem_singleton _)
    by_cases h1 : width p x = 1
    · obtain ⟨i,eq⟩ := nodeLift_single p x h1
      rw [eq,map_inv]
      exact seen_single_inv (mk i) _ (Set.mem_singleton _)
    by_cases hm : width p x = p.length
    · rw [nodeLift_full p h y x hm]
      exact id _ (Set.mem_singleton _)
    by_cases hn : width p x = p.length-1
    · obtain ⟨i,eq⟩ := nodeLift_omitted p h y x hn
      rw [eq]
      exact seen_single_inv (mk i) _ (Set.mem_singleton _)
    exact assm _ ⟨_,Or.inl ⟨x,⟨by omega,by omega⟩,rfl⟩,rfl⟩
  · exact mk i _ (Set.mem_singleton _)


theorem seen_stable_arcs (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    {Z : Type*} [TopologicalSpace Z] (j : C(SphereSpace p h,Z))
    (d : LocalSystems.Tests p → ℕ) (e : Fin p.length → ℕ)
    (hd : ∀ x, 2 ≤ width p x → width p x+2 ≤ p.length → d x ≠ 0) (he : ∀ i, e i ≠ 0)
    (hn : ∀ x, 2 ≤ width p x → width p x+2 ≤ p.length → ∃ c : Z,
      Tendsto (j ∘ nodeArc p h y x (d x))
        (Filter.comap (fun z : Arc.Rim => z.val) (𝓝 (0 : ℂ))) (𝓝 c))
    (hm : ∀ i, ∃ c : Z, Tendsto (j ∘ markingArc p h y i (e i))
      (Filter.comap (fun z : Arc.Rim => z.val) (𝓝 (0 : ℂ))) (𝓝 c)) :
    LocalSystems.Edge.Seen j (sphereBase p h y)
      (Group.conjugatesOfSet (framedSpherePush p h y '' tested p)) := by
  apply seen_stable_tests p h y j
  rintro _ ⟨_, hx, rfl⟩
  rcases hx with (⟨x,hx,rfl⟩ | ⟨i,rfl⟩)
  · obtain ⟨c, hc⟩ := hn x hx.1 hx.2
    exact seen_arc j (nodeArc p h y x (d x)) _ Arc.boundary _ (d x) (hd x hx.1 hx.2)
      (nodeArc_value p h y x (d x)) hc _ (Set.mem_singleton _)
  · obtain ⟨c, hc⟩ := hm i
    exact seen_arc j (markingArc p h y i (e i)) _ unitCircle _ (e i) (he i)
      (markingArc_value p h y i (e i)) hc _ (Set.mem_singleton _)



end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
