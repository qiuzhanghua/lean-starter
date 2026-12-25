module

@[expose] public section

def f (n: Nat) : String := toString n
def g (s: String) : Bool := s.length > 0
#check fun (x: Nat) => g (f x)

def compose (α β γ : Type) (g: β → γ) (f: α → β) (x : α) : γ := g (f x)
#check compose

def doTwice (α : Type) (h : α → α) (x : α) : α := h (h x)

-- 用 `compose` 定义：`h` 和 `h` 复合，再作用到 `x` 上
-- def doTwice (α : Type) (h : α → α) (x : α) : α := compose α α α h h x

#check doTwice

example : doTwice Nat (fun n => n + 1) 3 = 5 := rfl

end
