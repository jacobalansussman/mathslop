import Book.Finite
import Book.DP
namespace Book

def tab (d N : ℕ) := ((List.range (N+1)).map (proj d)).toArray

def stepCheck (d N : ℕ) := DP.test (tab d N) (tab (d+1) N) N

def minimumCheck (d : ℕ) := every 0 (M d - 1) (fun t => decide (t ≤ proj d t))

def limit := 50094

end Book
