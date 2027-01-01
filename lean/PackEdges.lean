import PackOrdinal

/-! 把题面的红色严格递增副本、蓝三角与后邻点有限集逐一转到自然数元组。 -/
noncomputable section
open Set Ordinal PackTriangle PackFinite
open scoped Ordinal
namespace Independent592.FinitePower
universe u
variable {α : Ordinal.{u}} {n : ℕ}

def Loses (c : Edge α → Colour) :=
  ¬ ((∃ f : α.ToType → α.ToType, ∃ hf : StrictMono f,
      ∀ i j (hij : i < j), c ⟨(f i,f j),hf hij⟩ = .red) ∨
    (∃ i j k : α.ToType, ∃ hij : i < j, ∃ hjk : j < k,
      c ⟨(i,j),hij⟩ = .blue ∧ c ⟨(i,k),hij.trans hjk⟩ = .blue ∧ c ⟨(j,k),hjk⟩ = .blue))

def relation (c : Edge α → Colour) (i j : α.ToType) := ∃ h : i < j, c ⟨(i,j),h⟩ = .blue

def decode (c : Edge (heightN.{u} n) → Colour) : Graph n :=
  fun x y => relation c (coords n x) (coords n y)
open scoped Classical in
def encode (G : Graph n) (p : Edge (heightN.{u} n)) : Colour :=
  if G ((coords n).symm p.val.1) ((coords n).symm p.val.2) then .blue else .red

variable {c : Edge (heightN.{u} n) → Colour} {G : Graph n}

theorem roundtrip (ord : ∀ x y, G x y → PackFinite.Lex x y) :
    decode (encode.{u} G) = G := by
  funext x y
  apply propext
  constructor
  · rintro ⟨h,e⟩
    simpa [encode] using e
  intro h
  exact ⟨coords_lt.mpr (ord x y h),by simp [encode,h]⟩

theorem decoded_bad : Bad (decode c) ↔ Loses c := by
  classical
  constructor
  · rintro ⟨tri,hit⟩ (⟨f,h,red⟩|⟨i,j,k,ij,jk,e,t,w⟩)
    · let F := fun x => (coords n).symm (f (coords n x))
      have mono : Emb F := fun _ _ p => back_lt.mpr (h (coords_lt.mpr p))
      obtain ⟨x,y,lt,p⟩ := hits_emb.mp hit F mono
      have xy := coords_lt.{u}.mpr (mono.reflect lt)
      have ed : relation c (f (coords n x)) (f (coords n y)) := by
        simpa only [decode,F,Equiv.apply_symm_apply] using p
      obtain ⟨_,ed⟩ := ed
      rw [red _ _ xy] at ed
      contradiction
    have get (x y : (heightN.{u} n).ToType) (v : relation c x y) :
        decode c ((coords n).symm x) ((coords n).symm y) := by
      simpa only [decode,Equiv.apply_symm_apply] using v
    exact tri _ _ _ (get i j ⟨ij,e⟩) (get i k ⟨ij.trans jk,t⟩) (get j k ⟨jk,w⟩)
  intro no
  refine ⟨?_,hits_emb.mpr ?_⟩
  · rintro x y z ⟨ij,u⟩ ⟨_,v⟩ ⟨jk,w⟩
    exact no (.inr ⟨_,_,_,ij,jk,u,v,w⟩)
  intro F mono
  let f := fun i => coords.{u} n (F ((coords n).symm i))
  have h : StrictMono f := fun _ _ ij => coords_lt.mpr (mono _ _ (back_lt.mpr ij))
  by_contra miss
  apply no
  refine .inl ⟨f,h,?_⟩
  intro i j ij
  cases hc : c ⟨(f i,f j),h ij⟩ with
  | red => rfl
  | blue => exact (miss ⟨_,_,mono _ _ (back_lt.mpr ij),h ij,hc⟩).elim

theorem within_iff {g : Ordinal.{u} → ℕ} : Within c g ↔ Capped (decode c) (g ∘ val) := by
  classical
  constructor
  · intro h x
    obtain ⟨L,l,q⟩ := h (coords n x)
    rw [coords_idx] at l
    refine ⟨L.toList.map (coords n).symm,by rw [List.length_map,Finset.length_toList]; exact l,?_⟩
    rintro y ⟨lt,e⟩
    exact List.mem_map.mpr ⟨_,Finset.mem_toList.mpr (q _ lt e),Equiv.symm_apply_apply _ _⟩
  intro h i
  obtain ⟨L,l,q⟩ := h ((coords n).symm i)
  have eq : val ((coords n).symm i) = idxOf i := by
    rw [← coords_idx,Equiv.apply_symm_apply]
  simp only [Function.comp_apply,eq] at l
  refine ⟨(L.map (coords n)).toFinset,(List.toFinset_card_le _).trans (by rw [List.length_map]; exact l),?_⟩
  intro j ij b
  have p : decode c ((coords n).symm i) ((coords n).symm j) := by
    simp only [decode,Equiv.apply_symm_apply]
    exact ⟨ij,b⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,q _ p,Equiv.apply_symm_apply _ _⟩)

theorem budget_model (n : ℕ) (g : Ordinal.{u} → ℕ) :
    ¬ BudgetRamsey (heightN n) g ↔ BudgetBad (n:=n) (g ∘ val) := by
  classical
  constructor
  · intro miss
    obtain ⟨c,p⟩ := not_forall.mp miss
    obtain ⟨low,no⟩ := not_imp.mp p
    exact ⟨_,decoded_bad.mpr no,within_iff.mp low⟩
  rintro ⟨G,⟨tri,hit⟩,cap⟩ ok
  let H := fun x y => PackFinite.Lex x y ∧ G x y
  have h : Bad H := by
    refine ⟨fun _ _ _ a b d => tri _ _ _ a.2 b.2 d.2,?_⟩
    intro S high
    obtain ⟨x,hx,y,hy,t,e⟩ := hit _ high
    exact ⟨x,hx,y,hy,t,t,e⟩
  have le : Capped H (g ∘ val) := by
    intro x
    obtain ⟨L,l,p⟩ := cap x
    exact ⟨_,l,fun y t => p y t.2⟩
  have e : decode (encode.{u} H) = H := roundtrip (fun _ _ t => t.1)
  have lose : Loses (encode.{u} H) := decoded_bad.mp (by rwa [e])
  exact lose (ok _ (within_iff.mpr (by rwa [e])))

theorem budget_grid (n : ℕ) (g : Ordinal.{u} → ℕ) :
    BudgetRamsey (heightN (n+4)) g ↔ GridLow (n:=n+2) (g ∘ val) := by
  exact not_iff_not.mp ((budget_model _ g).trans budget_iff)

theorem budget_small {n : ℕ} (h : n < 4) (g : Ordinal.{u} → ℕ) :
    BudgetRamsey (heightN n) g := by
  by_contra no
  exact small_no_budget h ((budget_model _ _).mp no)

end Independent592.FinitePower
#print axioms Independent592.FinitePower.decoded_bad
#print axioms Independent592.FinitePower.budget_grid
#print axioms Independent592.FinitePower.budget_small
