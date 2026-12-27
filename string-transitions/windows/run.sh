set -eu
g++ -std=c++17 -O3 -shared -fPIC boxes.cpp -o boxes.so
while read -r key left right threshold pieces ; do
    echo "$key"
    python -B ball.py "$key.txt" .51228065 10 "$pieces" "$left" "$right" "$(cat "$key.num")" "$threshold"
done < windows.txt
